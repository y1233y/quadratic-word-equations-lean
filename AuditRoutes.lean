import Qwe
import Lean

/-! In addition to the full proof-value traversal in AuditPaper, export
two graphs for checking an ordered route through specified lemma bodies.
The second traversal skips binder types and syntactically unused lets
and immediate lambda arguments. It does not establish logical necessity. -/
open Lean
structure Gather where
  seen : Std.HashSet Expr := {}
  names : NameSet := {}

partial def scan (e : Expr) : StateM Gather Unit := do
  if (← get).seen.contains e then return
  modify (fun a => { a with seen := a.seen.insert e })
  match e with
  | .const n _ => modify (fun a => { a with names := a.names.insert n })
  | .app f x =>
    scan f
    match f with
    | .lam _ _ b _ => if b.hasLooseBVar 0 then scan x
    | _ => scan x
  | .letE _ _ v b _ =>
    scan b
    if b.hasLooseBVar 0 then scan v
  | .lam _ _ b _ => scan b
  | .mdata _ b | .proj _ _ b => scan b
  | _ => return
private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some ci := env.checked.get.find? n then
    if let some v := ci.value? true then
      for a in v.getUsedConstants do visit env a
run_cmd do
  let env ← getEnv
  let (_, nodes) := (do
    visit env ``Qwe.Paper.theorem1
    visit env ``Qwe.Paper.theorem2
    visit env ``Qwe.Paper.corollary3
    visit env ``Qwe.Paper.verified
    -- Include the unused general result so negative tests distinguish
    -- an absent declaration from a declaration off the main paths.
    visit env ``Qwe.Rauzy.PaperChord.general_order
    visit env ``Qwe.Rauzy.Cost.run_length
    visit env ``Qwe.Rauzy.Seven.delete_high
    visit env ``Qwe.Rauzy.Return.obstruction
    visit env ``Qwe.Rauzy.Return.condition_of_no_late
    visit env ``Qwe.Entry.noSmallFailures
    visit env ``Qwe.Rauzy.Seven.bounds_on_points
    visit env ``Qwe.Rauzy.Seven.bounds
    visit env ``Qwe.Dual.layout_size
    visit env ``Qwe.Signed.Blocks.inversion_graph
    visit env ``Qwe.Rauzy.Near.root_half_two
    visit env ``Qwe.PaperExchange.six_alternative
    visit env ``Qwe.PaperExchange.fourteen_step_bridge
    visit env ``Qwe.PaperExchange.finiteCheck23
    visit env ``Qwe.Rauzy.Diagram.Numbered.exchange_edge
    visit env ``Qwe.Entry.Distance.entry_table
    visit env ``Qwe.Rauzy.PaperChord.Tour.circuit_nullity
    visit env ``Qwe.Rauzy.EightPairs.number_eight_arm
    visit env ``Qwe.Rauzy.EightPairs.number_eight_candidate
    visit env ``Qwe.Rauzy.Shuffle.Interval.marker_cost
    visit env ``Qwe.Rauzy.Diagram.before_length
    visit env ``Qwe.Rauzy.PaperChord.Tour.Quotient.lift_and_read
    visit env ``Qwe.Rauzy.Near.lemma36_all
    visit env ``Qwe.Rauzy.Near.lemma37_first
    visit env ``Qwe.Rauzy.Return.Paper.inside_step
    visit env ``Qwe.Signed.pieces_iff_paperPieces
    visit env ``Qwe.Rauzy.Paper.lemma22).run {}
  let raw ← IO.FS.Handle.mk ".lake/all-references.tsv" .write
  let out ← IO.FS.Handle.mk ".lake/body-references.tsv" .write
  for c in nodes.toList do
    if let some ci := env.checked.get.find? c then
      if let some v := ci.value? true then
        let m := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous
        if m.toString.startsWith "Qwe." then
          raw.putStrLn (String.intercalate "\t" (m.toString :: c.toString ::
            (v.getUsedConstants.toList.map fun a => a.toString)))
          let (_, gathered) := (scan v).run {}
          out.putStrLn (String.intercalate "\t" (m.toString :: c.toString ::
            (gathered.names.toList.map fun a => a.toString)))
  logInfo m!"Scan finished"
