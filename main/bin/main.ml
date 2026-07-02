open Library.Ast
open Library.Env
open Library.Interpreter
open OUnit2

let extractEnv (env: value): value env = (
  match env with
  | Env(e) -> e
  | _ -> []
);;

let isEmptytEnv (env: value env): value = (
  match env with
  | [] -> Bool true
  | _ -> Bool false
);;

let expTrust = (
  Trust(
    "trustB",
    (
      Let(
        "password",
        Private,
        (CstS "abcd"),
        (
          Let(
            "checkPassword",
            Private,
            (
              Fun(
                "guess",
                ((Prim("cmp", Var("password"), Var("guess"))))
              )
            ),
            Handle("checkPassword")
          )
        )
      )
    )
  )
);;

let expIncludePsw = Include(Trusted, "myFilter", (Let("ext", Public, (CstS "abcd"), (EndInclude))));; 
let expExecPsw = Execute("myFilter", (HandleCall("checkPassword", Var("ext"))));;

let test = ( (*Trust block expression*)
  let envOne, taintOne = eval expTrust [] false Trusted in (* Env(e)*)
    let envOneR = extractEnv envOne in 
      let envOneBool = isEmptytEnv envOneR in 
        match envOneBool with
        | Bool true -> failwith "TRUST ENV ERROR: is empty"
        | Bool false -> ( (*Include expression*)
            let envTwo, taintTwo = eval expIncludePsw envOneR taintOne Trusted in (* Env(e)*)
              let envTwoR = extractEnv envTwo in 
                let envTwoBool = isEmptytEnv envTwoR in
                  match envTwoBool with 
                  | Bool true -> failwith "INCLUDE ENV ERROR: is empty"
                  | Bool false -> ( (*Execute expression with HandleCall*)
                      let res, tRes = eval expExecPsw envTwoR taintTwo Trusted in
                      if tRes = true then failwith "EXECUTE ERROR: Tainted execution"
                      else (res)
                  )
                  | _ -> Unbound
        )
        | _ -> Unbound
);;

let testing = "A-TEST-SUITE" >::: [
  "checkPassword" >:: (fun _ -> assert_equal (Bool true) (test));
]

let _ = run_test_tt_main testing;;
