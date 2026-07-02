open Env
open Ast

(*Interpreter*)                           
let rec eval (e : expr) (env : value env) (t:bool) (slvl: trust): value * bool =
  match e with
  | CstI i -> (Int i, t)
  | CstB b -> (Bool b, t)
  | CstS s -> (String s, t)
  | Var x -> (lookup env x, t_lookup env x)
  | Let (x,conf, eRhs, letBody) -> ( 
      match slvl,conf with
      | Untrusted,Private -> failwith "LET Error: Can't make a private declaration outside the Trust block."
      | Trusted,Private -> failwith "LET Error: Can't make a private declaration outside the Trust block."
      | TrustedBlock,Public -> failwith "LET Error: Can't make a public declaration in a Trust Block."
      | _ -> let xVal, t1 = eval eRhs env t slvl in
              let letEnv = (x, xVal,t1)::env in
                eval letBody letEnv t1 slvl  
  )      
  (*Primitive with a single operand*)
  | SPrim (ope,e1) -> (
      let v1,t1 = eval e1 env t slvl in 
        match (ope,v1) with
        | "not", Bool i1 -> (Bool (not i1), t1)
        | "iszero", Int i1 -> (Bool (if i1=0 then true else false), t1)
        | _,_ -> failwith "SPRIM Error: Unknown primitive or wrong type."
  )
  (*Primitive with a binary operation*)
  | Prim (ope,e1,e2) -> (
      let v1,t1 = eval e1 env t slvl in
        let v2,t2 = eval e2 env t slvl in
          match (ope,v1,v2) with
          | "*", Int i1, Int i2 -> (Int (i1 * i2), t1 || t2)
          | "+", Int i1, Int i2 -> (Int (i1 + i2),  t1 || t2)
          | "-", Int i1, Int i2 -> (Int (i1 - i2), t1 || t2)
          | "=", Int i1, Int i2 ->  (Bool (if i1 = i2 then true else false), t1 || t2)
          | "<", Int i1, Int i2 -> (Bool (if i1 < i2 then true else false), t1 || t2)
          | ">", Int i1, Int i2 -> (Bool (if i1 > i2 then true else false), t1 || t2)
          | "or", Bool i1, Bool i2 -> (Bool (i1 || i2), t1 || t2)
          | "and", Bool i1, Bool i2 -> (Bool (i1 && i2), t1 || t2)
          | "cmp", String s1, String s2 -> (Bool (if(String.compare s1 s2) = 0 then true else false), t1 || t2)
          | _ -> failwith "PRIM Error: Unknown primitive or wrong type."
  )
  | If (e1, e2, e3) -> (      
      let v1, t1 = eval e1 env t slvl in
        match v1 with
        | Bool true -> let v2, t2 = eval e2 env t slvl  in (v2, t1 || t2)
        | Bool false -> let v3, t3 = eval e3 env t slvl  in (v3, t1 || t3)
        | _ -> failwith "IF ERROR: Unexpected condition."      
  )
  | Fun (x, fBody) -> (Closure (x, fBody, env),t)
  | Call (eFun, eArg) -> ( (*eFun:Fun ide, eArg:Actual parameter*)
      let fClosure, f_t = eval eFun env t slvl in
        match fClosure, f_t with
        | Closure (x, fBody, fDeclEnv),_ ->
            let xVal, tVal = eval eArg env f_t slvl in
              let fBodyEnv = (x, xVal, tVal)::fDeclEnv in (*update Env with actual param eval*)
                let f_res,t_res = eval fBody fBodyEnv tVal slvl  in
                  (f_res, t_res)
        | _ -> failwith "CALL Error: (Closure) not found."
  )
  | Abort msg -> failwith msg
  | GetInput (e) -> eval e env true slvl
  | Trust (id,body) -> (
    (*Lookup to find an already defined Trust block*)
      if (clean_lookup env id) = 1 then
        failwith ("TRUSTED BLOCK Error: (" ^ id ^ ") is already declared as a Trusted Block.")
      else if slvl = TrustedBlock then
        failwith ("TRUSTED BLOCK Error: can't declare a Trusted Block inside another one.")
      else if slvl = Untrusted then 
        failwith ("TRUSTED BLOCK Error: can't declare a Trusted Block inside of Untrusted code.")
      else
        let blockEnv = [] in
          let evalRes, evalTaint = eval body blockEnv t TrustedBlock in
            match evalRes with (*evalRes must be a ClosureTrustBlock, a Handle eval return (the last Trust expr)*)
            | ClosureTrustBlock(_) -> (let _ = assert (evalTaint=false) in
                                        let extEnv = (id,evalRes,evalTaint)::env in
                                          eval (EndTrustBlock(id)) extEnv evalTaint slvl
            )
            | _ -> failwith "TRUST Block Error: The Block ended with an expression different than an Handle."
  )
  | Handle (ideFun) -> (
    (*Lookup the Handle ide and match the Fun closure, returning a ClosureTrustBlock along the taintness*)
      if slvl != TrustedBlock then failwith "HANDLE Error: Cannot declare a Handle Function outside the Trust block."
      else let res,resTaint = eval (Var(ideFun)) env t slvl in (*here env is the Trust env*)
        match res with
        | Closure(_) -> let _ = assert (resTaint=false) in
                          (ClosureTrustBlock(env), resTaint) 
        |_-> failwith "HANDLE Error: no such identifier found in the Block environment."
  )
  | HandleCall(idHandle, paramHandle) -> (
      let handleFlag, handleTaint = eval (Var(idHandle)) env t slvl in
        let _ = assert (handleTaint=false) in
        match handleFlag with (*Trusted Block Env extraction, throughout its ide:HandleFlag*)
        | HandleFlag(idTB) -> (
            let tbClosure, tbTaint = eval (Var(idTB)) env handleTaint slvl in
              let _ = assert (tbTaint=false) in
              match tbClosure with
              | ClosureTrustBlock(tbEnv) -> (
                  match paramHandle with
                  | Var(id) -> (
                    let paramRes, paramTaint = eval (Var(id)) env tbTaint slvl in
                        let callRes, callTaint = eval (Call(Var(idHandle),Var(id))) ((id, paramRes,paramTaint)::tbEnv) paramTaint TrustedBlock in
                          let _ = assert(callTaint=false) in (callRes, callTaint)
                  ) 
                  | CstI(n) -> (
                    let callRes, callTaint = eval (Call(Var(idHandle), (CstI n))) tbEnv tbTaint TrustedBlock in
                      let _ = assert(callTaint=false) in (callRes, callTaint)
                  )
                  | CstS(s) -> (
                    let callRes, callTaint = eval (Call(Var(idHandle), (CstS s))) tbEnv tbTaint TrustedBlock in
                      let _ = assert(callTaint=false) in (callRes, callTaint)
                  )
                  | CstB(b) ->(
                    let callRes, callTaint = eval (Call(Var(idHandle), (CstB b))) tbEnv tbTaint TrustedBlock in
                      let _ = assert(callTaint=false) in (callRes, callTaint)
                  )
                  | _ -> failwith "HANDLE CALL Error: (Exp) passed was not accepted."
              )
              | _ -> failwith "HANDLE CALL Error: (TB Env) is not found."
        ) 
        | _ -> failwith "HANDLE CALL: (Handle Tag) not found."
  )
  | EndTrustBlock (i) ->( (*i:Trust block ide*)
      let res, resT = eval (Var(i)) env t slvl in
        match res with 
        | ClosureTrustBlock(envBlock) -> ( (*Trust ide found, res is ClosureTrustBlock*)
          let rec extractHandle env : ide = ( (*go through the Trust env until the Closure and take ide*)
            match env with
            | [] -> "None" 
            | (fIde,fVal,_)::tail -> ( 
              match fVal with
              | Closure(_) -> (fIde)
              | _ -> extractHandle tail
            )
          ) in
              let hName = extractHandle envBlock in
                if hName = "None" then failwith "END-TRUSTED-BLOCK Error: (Handle) no such identifier found."
                else let newEnv = (hName,HandleFlag(i),resT)::env in (*insert into env hName:handle ide, HandleFlag(i):Trust ide, taint status*)
                  (Env(newEnv),resT)
        )
        | _ -> failwith "END-TRUSTED-BLOCK Error: No (ClosureTrustedBlock) in the environment. Error."
  )
  | Include(pluginTrust, id, funBody) -> ( 
      match slvl with
      | TrustedBlock -> failwith "INCLUDE Error: Cannot include a Plug-In inside a Trust block."
      | _ -> ( if pluginTrust = TrustedBlock then failwith "INCLUDE Error: Plugin cannot be a Trusted Block."
                else let newEnv = (id,ClosureInclude(pluginTrust,funBody),true)::env in (*push inside env Plug-in ide, ClosureInclude and taint status*)
                            if String.length id = 0 && funBody = Empty then (*Include ide and body not null*)
                              failwith "INCLUDE Error: Empty Include."
                            else (Env(newEnv),t)
      )
  )
  | Empty -> failwith "EMPTY: Null value"
  | EndInclude -> (ExecuteCheck env,t) (*last Include expr, as for the Trust block we have the Handle*)
  | Execute(incId,executeBody)->( (*incId:Plugin ide*)
      let exValue, exTaint = eval (Var(incId)) env t slvl in (*Lookup with plugin ide*)
      match exValue with (*if lookuped value is a ClosureInclude, eval the plugin body*)
          | ClosureInclude(incTrust,incBody) -> (
            match incTrust with
            | Trusted -> ( (*Trusted plugin declared*)
              let pluginVal, pluginTaint = eval incBody env false Trusted in (*safe plugin assumption*)
              match pluginVal with (*we expect the last Include expr value, ExecuteCheck to eval the executeBody*)
                  | ExecuteCheck(pluginEnv) -> eval executeBody pluginEnv pluginTaint slvl
                  | _-> failwith "EXECUTE Error: PluginCode Error."
            )
            | Untrusted -> ( (*Untrusted plugin declared*)
              let pluginVal, pluginTaint = eval incBody env exTaint Untrusted in (*unsafe plugin assumption*)
              match pluginVal with (*we expect the last Include expr value, ExecuteCheck to eval the executeBody*)
                  | ExecuteCheck(pluginEnv)-> eval executeBody pluginEnv pluginTaint slvl
                  | _ -> failwith "EXECUTE Error: PluginCode Error."
            )
            | TrustedBlock -> failwith "EXECUTE PLUGIN: Cannot execute a plugin inside the Trusted Block."
          )
          | _->failwith "EXECUTE INCLUDE: Plugin identifier was not found in the current environment."
  )
