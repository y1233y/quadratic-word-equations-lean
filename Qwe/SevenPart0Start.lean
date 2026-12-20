import Qwe.SevenCheck

/-! Encoded witnesses. Qwe.SevenCheck independently enumerates the inputs. -/
namespace Qwe.Rauzy.Seven
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private def cert0 : List Cert := [
  ]

theorem pass0 : Checked (part 0 1) 0 0 0 := by
  apply checked (cs := cert0)
  decide +kernel

private def cert1 : List Cert := [
  (2, 12, 0), (2, 24, 0), (2, 20, 0), (0, 1, 1),
  (2, 12, 0), (1, 1, 1), (0, 2234924383, 4742329), (2, 254, 0)]

theorem pass1 : Checked (part 1 1) 2 1 5 := by
  apply checked (cs := cert1)
  decide +kernel

private def cert2 : List Cert := [
  (2, 12, 0), (2, 48, 0), (2, 48, 0), (2, 48, 0),
  (2, 12, 0), (0, 26897914228, 3799342047), (0, 105750900, 64933562), (0, 1092401, 8989881),
  (2, 12, 0), (1, 816497, 78262), (1, 106867052, 15775478), (0, 832210666, 6897239222)]

theorem pass2 : Checked (part 2 1) 4 2 6 := by
  apply checked (cs := cert2)
  decide +kernel

private def cert3 : List Cert := [
  (2, 24, 0), (2, 24, 0), (2, 48, 0), (2, 48, 0),
  (2, 40, 0), (2, 40, 0), (0, 6500639, 921018), (2, 230, 0),
  (2, 24, 0), (2, 24, 0), (0, 1117975976, 32934070), (2, 214, 0),
  (0, 52489456, 848310), (2, 206, 0)]

theorem pass3 : Checked (part 3 1) 3 0 11 := by
  apply checked (cs := cert3)
  decide +kernel

private def cert4 : List Cert := [
  (2, 12, 0), (2, 24, 0), (2, 20, 0), (2, 48, 0),
  (2, 12, 0), (2, 40, 0), (2, 36, 0), (1, 51495455, 86931901818),
  (2, 12, 0), (2, 24, 0), (2, 20, 0), (1, 42044404255, 16459118),
  (2, 12, 0), (1, 15978208, 3732496749), (1, 102821344, 909626)]

theorem pass4 : Checked (part 4 1) 0 4 11 := by
  apply checked (cs := cert4)
  decide +kernel

private def cert5 : List Cert := [
  (2, 12, 0), (2, 72, 0), (2, 68, 0), (0, 52011244, 979680223),
  (2, 12, 0), (1, 3479, 35310), (0, 2234935631, 8194230), (2, 254, 0)]

theorem pass5 : Checked (part 5 1) 2 1 5 := by
  apply checked (cs := cert5)
  decide +kernel

private def cert6 : List Cert := [
  (2, 12, 0), (2, 96, 0), (2, 96, 0), (2, 96, 0),
  (2, 12, 0), (0, 13448957018, 998956410), (0, 104020335, 93753), (1, 2189865, 899234108),
  (2, 12, 0), (1, 816181, 69046), (1, 1609327, 3766841), (1, 3536044, 9065951)]

theorem pass6 : Checked (part 6 1) 2 4 6 := by
  apply checked (cs := cert6)
  decide +kernel

end Qwe.Rauzy.Seven
