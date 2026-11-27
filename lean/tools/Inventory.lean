import Lean

/-! Hypothesis inventory (audit tool, not part of the bundle).

`tools/inventory.py` writes this file's companion `Inventory_run.lean`, which imports the bundle and
calls `#hyps` on every theorem that PROOF_MAP.md cites.  For each theorem it prints one line per
hypothesis (every binder, before or after the colon, whose type is a proposition, including instance
arguments of class `Prop`), with the binder name, its binder kind and its type on one line. -/

open Lean Meta Elab Command

partial def collectHyps (e : Expr) : MetaM (Array (Name × String × String)) := do
  match e with
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x => do
      let rest ← collectHyps (b.instantiate1 x)
      if ← isProp t then
        let kind := match bi with
          | .instImplicit => "inst" | .implicit => "impl" | .strictImplicit => "impl" | _ => "expl"
        let s := (toString (← ppExpr t)).replace "\n" " "
        let s := String.intercalate " " ((s.splitOn " ").filter (· ≠ ""))
        return #[(n, kind, s)] ++ rest
      else return rest
  | .letE n t v b _ =>
    withLetDecl n t v fun x => collectHyps (b.instantiate1 x)
  | .mdata _ e => collectHyps e
  | _ => return #[]

elab "#hyps " id:ident : command => do
  let n := id.getId
  let env ← getEnv
  let some info := env.find? n | logError m!"HYPS-MISSING {n}"; return
  let hs ← liftTermElabM <| collectHyps info.type
  let mut out := s!"HYPS-BEGIN {n} {hs.size}\n"
  for (h, k, s) in hs do
    out := out ++ s!"HYP\t{n}\t{h}\t{k}\t{s}\n"
  logInfo out
