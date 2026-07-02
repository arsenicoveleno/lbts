open Library.Ast
open Library.Env
open Library.Interpreter
open OUnit2

(*Expression and Env to test
  Let
*)
let expLet = Let("y", Public, (CstI 2), (Prim("+", Var("x"), Var("y"))));;
let envLet = [("x", Int 1, false)];;

(*Expression to test
  "Raw" GetInput
*)
let expGetInput = GetInput(CstS "a network input");;

(*Expression and Env to test
  If
*)
let expIf = If((Prim("=", Var("x"), Var("y"))), (Prim("-", Var("x"), Var("y"))), (Prim("+", Var("x"), Var("y"))));;
let envIf1 = [("x", Int 2, false); ("y", Int 2, false)];;
let envIf2 = [("x", Int 1, false); ("y", Int 2, false)];;

(*Expression and Env to test
  Fun and Call
*)
let expFun = Fun("x1", (Prim("+", Var("x1"), (CstI 1))));;
let returnFun = Closure("x1", (Prim("+", Var("x1"), (CstI 1))), []);;
let expCall = Let("sum", Public, (expFun), (Call(Var "sum", Var "x")));;
let envCall = [("x", Int 3, false); ("y", Int 2, false)];;

(*Expression and Env to test
  Trust
*)
let expTrust = (
  Trust(
    "trustB1",
    (
      Let(
        "x",
        Private, 
        (CstI 1),
        ( 
          Let(
            "sum",
            Private,
            (
              Fun(
                "y",
                ((Prim("+", Var("x"), Var("y"))))
              )
            ),
            Handle("sum")
          )
        )
      )
    )
  )
);;
let envTrust = [("sum", HandleFlag "trustB1", false); 
  ("trustB1", ClosureTrustBlock [("sum", Closure ("y", Prim ("+", Var "x", Var "y"), [("x", Int 1, false)]), false);
  ("x", Int 1, false)], false)];;

(*Env to test
  Handle
*)
let envHandle = [("sum", Closure ("y", Prim ("+", Var "x", Var "y"), [("x", Int 1, false)]), false)];;

(*Expression and Env to test
  Include
*)
let expInclude = Include(Untrusted, "plugin",Let("f",Public,Fun("z",Prim("+",Var "x",CstI 5)),EndInclude));;
let envInclude = [("plugin", ClosureInclude(Untrusted, (Let("f",Public,Fun("z",Prim("+",Var "x",CstI 5)),EndInclude))), true)];;

(*Expression and Env to test
  Execute
*)
let expExecMul = Execute("pluginMul", (Let("n1", Public, (CstI 3), (Call(Var("mul"), Var("n1"))))));;
let expExecMul1 = Execute("pluginMul", (Let("n1", Public, (GetInput(CstI 3)), (Call(Var("mul"), Var("n1"))))));;
let envIncludeMul = [("pluginMul", ClosureInclude(Untrusted, (Let("mul", Public, (Fun("n1", Prim("*", Var("n1"), CstI 2))), (EndInclude)))), true)];;

(*Expression and Env to test
  HandleCall(s)
*)
let expHandleCall1 = (Let("n", Public, (CstI 10), (HandleCall("sum", Var("n")))));;
let expHandleCall2 = (HandleCall("sum", (CstI 7)));;

(*Expression and Env to test
  Execute (HW1 Text)
*)
let expExecPsw = Execute("myFilter", (HandleCall("checkPassword", Var("ext"))));;
let envExecCheckPSW = [
  ("myFilter", ClosureInclude (Untrusted, Let ("ext", Public, CstS "abcd", EndInclude)), false);
  ("checkPassword", HandleFlag "trustB2", false);
  ("trustB2", ClosureTrustBlock[
    ("checkPassword", Closure ("guess", Prim ("cmp", Var "password", Var "guess"), [("password", String "abcd", false)]), false);
    ("password", String "abcd", false)
    ], false)
  ];;

(*Test functions*)
let lookupTest name expected_output (env_i: value env) (ide_i: ide) = 
  name >:: (fun _ -> assert_equal expected_output (lookup env_i ide_i))

let taintLookupTest name expected_output (env_i: value env) (ide_i: ide) = 
  name >:: (fun _ -> assert_equal expected_output (t_lookup env_i ide_i))
let cleanLookupTest name expected_output (env_i: value env) (ide_i: ide) = 
  name >:: (fun _ -> assert_equal expected_output (clean_lookup env_i ide_i))

let evalTest name expected_output (exp_i: expr) (env_i: value env) (taint_i: bool) (sec_i: trust) =
  name >:: (fun _ -> assert_equal expected_output (eval exp_i env_i taint_i sec_i) ~msg:"Failed at Eval")

(*Test Battery*)
let tests = "Interpreter-Test-Suite" >::: [
  (*Lookup(s)*)
  lookupTest "lookup_x" (Int 1) ([("x", Int 1, false); ("y", Int 2, false)]) ("x": ide);
  taintLookupTest "t_lookup_x" (false) ([("x", Int 1, false); ("y", Int 2, true)]) ("x": ide);
  cleanLookupTest "clean_lookup_x" (1) ([("x", Int 1, false); ("y", Int 2, false)]) ("x": ide);
  (*Eval (Types)*)
  evalTest "eval_type_int" (Int 1, false) (CstI 1) [] false Trusted;
  evalTest "eval_type_bool" (Bool true, false) (CstB true) [] false Trusted;
  evalTest "eval_type_string" (String "Ok", false) (CstS "Ok") [] false Trusted;
  evalTest "eval_type_var" (Int 0, false) (Var "x") ([("x", Int 0, false); ("y", Int 2, false)]) false Trusted;
  (*Let*)
  evalTest "eval_let" (Int 3, false) expLet envLet false Trusted;
  (*Prim*)
  evalTest "eval_prim_int_mul" (Int 2, false) (Prim("*", Var "x", Var "y")) [("x", Int 2, false); ("y", Int 1, false)] false Trusted;
  evalTest "eval_prim_int_sum" (Int 3, false) (Prim("+", Var "x", Var "y")) [("x", Int 2, false); ("y", Int 1, false)] false Trusted;
  evalTest "eval_prim_int_sub" (Int 1, false) (Prim("-", Var "x", Var "y")) [("x", Int 2, false); ("y", Int 1, false)] false Trusted;
  evalTest "eval_prim_int_cmp" (Bool true, false) (Prim("=", Var "x", Var "y")) [("x", Int 1, false); ("y", Int 1, false)] false Trusted;
  evalTest "eval_prim_int_>" (Bool true, false) (Prim(">", Var "x", Var "y")) [("x", Int 2, false); ("y", Int 1, false)] false Trusted;
  evalTest "eval_prim_int_<" (Bool true, false) (Prim("<", Var "x", Var "y")) [("x", Int 1, false); ("y", Int 2, false)] false Trusted;
  evalTest "eval_prim_bool_and" (Bool false, false) (Prim("and", Var "x", Var "y")) [("x", Bool true, false); ("y", Bool false, false)] false Trusted;
  evalTest "eval_prim_bool_or" (Bool true, false) (Prim("or", Var "x", Var "y")) [("x", Bool true, false); ("y", Bool false, false)] false Trusted;
  evalTest "eval_prim_string_cmp" (Bool true, false) (Prim("cmp", Var "x", Var "y")) [("x", String "test", false); ("y", String "test", false)] false Trusted;
  (*SPrim*)
  evalTest "eval_sprim_bool_not" (Bool true,false) (SPrim("not",Var "x")) [("x",Bool false,false)] false Trusted;
  evalTest "eval_sprim_int_iszero" (Bool true,false) (SPrim("iszero",Var "x")) [("x",Int 0,false)] false Trusted;
  (*If*)
  evalTest "eval_if_1" (Int 0, false) expIf envIf1 false Trusted;
  evalTest "eval_if_2" (Int 3, false) expIf envIf2 false Trusted;
  (*Fun*)
  evalTest "eval_fun" (returnFun, false) expFun [] false Trusted;
  evalTest "eval_fun_call" (Int 4, false) expCall envCall false Untrusted;
  (*GetInput*)
  evalTest "eval_getinput" (String "a network input",true) expGetInput envLet false Trusted;
  (*Trust*)
  evalTest "eval_trust_block" (Env envTrust, false) expTrust [] false Trusted;
  (*Handle*)
  evalTest "eval_handle" (ClosureTrustBlock envHandle, false) (Handle "sum") envHandle false TrustedBlock;
  (*Include*)
  evalTest "eval_include" (Env envInclude, false) expInclude [] false Trusted;
  (*Execute*)
  evalTest "eval_exec_mul" (Int 6, true) expExecMul envIncludeMul false Trusted;
  evalTest "eval_exec_mul_getinput" (Int 6, true) expExecMul1 envIncludeMul false Trusted;
  (*HandleCall*)
  evalTest "eval_handleCall_Var" (Int 11, false) expHandleCall1 envTrust false Trusted;
  evalTest "eval_handleCall_int" (Int 8, false) expHandleCall2 envTrust false Trusted;
  evalTest "eval_handleCall_psw" (Bool true, false) expExecPsw envExecCheckPSW false Trusted;
];;

let _ = run_test_tt_main tests;;






