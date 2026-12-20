import Qwe.SevenPart0Start
import Qwe.SevenCheck

/-! Encoded witnesses. Qwe.SevenCheck independently enumerates the inputs. -/
namespace Qwe.Rauzy.Seven
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private def cert7 : List Cert := [
  (2, 12, 0), (2, 120, 0), (2, 116, 0), (1, 637809, 6954913146),
  (2, 12, 0), (0, 13370857770, 8035982714), (1, 143089208, 65806958), (2, 206, 0),
  (2, 12, 0), (1, 431, 1959), (0, 1117467807, 8161462), (2, 174, 0),
  (2, 12, 0), (0, 26741715642, 2485764590), (1, 205634899, 1870006), (2, 158, 0)]

private theorem pass7 : Checked (part 7 1) 3 4 9 := by
  apply checked (cs := cert7)
  decide +kernel

private def cert8 : List Cert := [
  (1, 235949535, 69928174), (2, 206, 0), (1, 105368890, 44925678), (1, 236168880, 949698934),
  (0, 26437732, 219586925), (0, 140591, 2383033), (2, 120, 0), (2, 120, 0),
  (1, 58988255, 360284790), (2, 206, 0), (2, 108, 0), (0, 13139, 16051),
  (1, 103590559, 377062006), (2, 206, 0), (2, 92, 0), (0, 105755880, 14817772141),
  (2, 48, 0), (2, 48, 0)]

private theorem pass8 : Checked (part 8 1) 4 5 9 := by
  apply checked (cs := cert8)
  decide +kernel

private def cert9 : List Cert := [
  (2, 12, 0), (2, 12, 0), (0, 104578460, 236829500), (2, 194, 0),
  (0, 28549302, 984302), (2, 194, 0), (0, 408117, 240825), (2, 194, 0),
  (2, 12, 0), (0, 836627258, 7298426), (1, 17941023, 7281530), (2, 174, 0),
  (2, 12, 0), (0, 209156956, 14605690), (1, 73053532, 7213422), (2, 158, 0),
  (2, 12, 0), (2, 48, 0), (2, 48, 0)]

private theorem pass9 : Checked (part 9 1) 5 2 12 := by
  apply checked (cs := cert9)
  decide +kernel

private def cert10 : List Cert := [
  (2, 24, 0), (2, 24, 0), (2, 68, 0), (0, 457021851, 841277686),
  (2, 68, 0), (1, 13032, 1170233), (2, 24, 0), (2, 24, 0),
  (1, 205637527, 994794169), (0, 1674951400, 1987817082), (0, 13294179099, 6144558262), (0, 17994523, 614807740)]

private theorem pass10 : Checked (part 10 1) 4 2 6 := by
  apply checked (cs := cert10)
  decide +kernel

private def cert11 : List Cert := [
  (1, 411270451, 2408822), (2, 182, 0), (1, 103562547, 163152502), (1, 291955802, 9163117),
  (1, 25701871, 1968310), (2, 182, 0), (2, 108, 0), (0, 1679, 109675),
  (1, 29520991, 239770591), (2, 182, 0), (2, 120, 0), (2, 120, 0),
  (1, 854857142, 298779830), (0, 420228784, 1954383030), (2, 92, 0), (1, 2532193, 69913973)]

private theorem pass11 : Checked (part 11 1) 2 7 7 := by
  apply checked (cs := cert11)
  decide +kernel

private def cert12 : List Cert := [
  (2, 24, 0), (2, 24, 0), (2, 24, 0), (2, 24, 0),
  (2, 24, 0), (2, 24, 0), (2, 96, 0), (2, 96, 0),
  (1, 1144713330, 192775790), (2, 214, 0), (0, 843279764, 48177846), (2, 182, 0),
  (2, 96, 0), (2, 96, 0), (0, 558095519, 437053116), (2, 206, 0),
  (1, 3339632, 15440569), (2, 174, 0)]

private theorem pass12 : Checked (part 12 1) 2 2 14 := by
  apply checked (cs := cert12)
  decide +kernel

private def cert13 : List Cert := [
  (2, 24, 0), (2, 24, 0), (2, 24, 0), (2, 24, 0),
  (2, 24, 0), (2, 24, 0), (2, 116, 0), (0, 1692227368, 19013731950),
  (0, 104408399, 246074), (0, 834938191, 1789822574), (1, 13357170, 91005114), (0, 52013172, 1844407674),
  (2, 108, 0), (1, 58944466, 460948206), (0, 139746992, 864319676), (0, 113018168, 3532905660),
  (1, 13358388, 493994298), (0, 843341488, 3555640502), (0, 52875892, 787645166), (2, 254, 0)]

private theorem pass13 : Checked (part 13 1) 8 3 9 := by
  apply checked (cs := cert13)
  decide +kernel

private def cert14 : List Cert := [
  (2, 24, 0), (2, 24, 0), (2, 24, 0), (2, 24, 0),
  (2, 24, 0), (2, 24, 0), (1, 36526776, 7147886), (2, 194, 0),
  (2, 182, 0), (2, 116, 0), (0, 7137492, 1274093), (1, 102065, 8826),
  (0, 28549938, 326337262), (2, 194, 0), (2, 174, 0), (2, 108, 0),
  (0, 57099858, 1135960310), (1, 8197528, 8570), (2, 60, 0), (1, 40877496, 11435615086),
  (0, 14275284, 7471665774)]

private theorem pass14 : Checked (part 14 1) 4 4 13 := by
  apply checked (cs := cert14)
  decide +kernel

def portion0 := ((((part 0 1) ++ ((part 1 1) ++ (part 2 1))) ++ (((part 3 1) ++ (part 4 1)) ++ ((part 5 1) ++ (part 6 1)))) ++ ((((part 7 1) ++ (part 8 1)) ++ ((part 9 1) ++ (part 10 1))) ++ (((part 11 1) ++ (part 12 1)) ++ ((part 13 1) ++ (part 14 1)))))
theorem covered0 : Checked portion0 45 41 123 := (merge (merge (merge pass0 (merge pass1 pass2)) (merge (merge pass3 pass4) (merge pass5 pass6))) (merge (merge (merge pass7 pass8) (merge pass9 pass10)) (merge (merge pass11 pass12) (merge pass13 pass14))))
end Qwe.Rauzy.Seven
