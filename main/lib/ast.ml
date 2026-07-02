open Env

type trust=
  | TrustedBlock
  | Trusted
  | Untrusted

type confidentiality=
  | Private
  | Public

(*ABSTRACT SYNTAX TREE*)
type expr =
  | CstI of int
  | CstB of bool
  | CstS of string
  | Var of ide 
  | Let of ide  * confidentiality * expr * expr
  | Prim of ide * expr * expr
  | SPrim of ide * expr (*Primitive with a single operand*)
  | If of expr * expr * expr
  | Fun of ide * expr
  | Call of expr * expr
  | Abort of string
  | GetInput of expr (*Taint source*)
  | Trust of ide*expr (*Trust block definition*)
  | Include of trust*ide*expr
  | Execute of ide*expr
  | EndTrustBlock of ide
  | EndInclude
  | Handle of ide
  | HandleCall of ide *expr
  | Empty

type value =
  | Int of int 
  | Bool of bool
  | String of string 
  | Closure of ide * expr * value env 
  | ClosureTrustBlock of value env 
  | HandleFlag of ide 
  | Env of value env 
  | ClosureInclude of trust*expr 
  | ExecuteCheck of value env
  | Unbound