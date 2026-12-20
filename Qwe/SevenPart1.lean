import Qwe.SevenPart1Start
import Qwe.SevenCheck

/-! Encoded witnesses. Qwe.SevenCheck independently enumerates the inputs. -/
namespace Qwe.Rauzy.Seven
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private def cert22 : List Cert := [
  (1, 213725938, 36348090), (2, 206, 0), (1, 143338727, 32776814), (2, 206, 0),
  (1, 103556683, 32174317), (1, 25647199, 1910382), (1, 421475570, 95199418), (0, 836627700, 211663676),
  (2, 60, 0), (0, 1003, 54963), (1, 53431410, 393446070), (2, 206, 0),
  (2, 120, 0), (2, 120, 0), (2, 116, 0), (1, 10381095, 10415014582)]

private theorem pass22 : Checked (part 22 1) 2 7 7 := by
  apply checked (cs := cert22)
  decide +kernel

private def cert23 : List Cert := [
  (1, 6426015, 2277750), (2, 230, 0), (1, 828486347, 31125741), (1, 146249652, 10110075758),
  (1, 236178783, 554282663), (2, 230, 0), (1, 478688103, 3999926), (2, 230, 0),
  (2, 24, 0), (2, 24, 0), (0, 3323544779, 3542729198), (0, 4498635, 581253308),
  (2, 120, 0), (2, 120, 0), (2, 116, 0), (1, 159457, 139119989),
  (2, 108, 0), (1, 464820, 3707077358)]

private theorem pass23 : Checked (part 23 1) 2 7 9 := by
  apply checked (cs := cert23)
  decide +kernel

private def cert24 : List Cert := [
  (2, 36, 0), (2, 36, 0), (0, 3345197108, 4133192374), (2, 194, 0),
  (2, 36, 0), (0, 836283444, 8193708654), (2, 36, 0), (0, 3323159071, 7626785462),
  (2, 24, 0), (2, 24, 0), (0, 51931083, 594764022), (2, 194, 0),
  (0, 816301, 8826), (2, 194, 0), (0, 6501323, 8430109046), (2, 182, 0),
  (0, 228511956, 2632680174), (2, 174, 0), (2, 24, 0)]

private theorem pass24 : Checked (part 24 1) 7 0 12 := by
  apply checked (cs := cert24)
  decide +kernel

private def cert25 : List Cert := [
  (2, 48, 0), (2, 48, 0), (2, 68, 0), (0, 1603992, 60015086),
  (2, 68, 0), (1, 3207476, 867574), (2, 48, 0), (2, 48, 0),
  (1, 12945323, 775764726), (1, 3292391, 8037742), (0, 209101415, 87999158), (1, 5019051, 5092732220)]

private theorem pass25 : Checked (part 25 1) 2 4 6 := by
  apply checked (cs := cert25)
  decide +kernel

private def cert26 : List Cert := [
  (2, 48, 0), (2, 48, 0), (2, 96, 0), (2, 96, 0),
  (2, 80, 0), (2, 80, 0), (0, 6612248, 862258798), (2, 206, 0),
  (2, 48, 0), (2, 48, 0), (0, 209070815, 4065462), (2, 174, 0),
  (0, 104023308, 4120755004), (2, 158, 0)]

private theorem pass26 : Checked (part 26 1) 3 0 11 := by
  apply checked (cs := cert26)
  decide +kernel

private def cert27 : List Cert := [
  (1, 14747359, 475809134), (2, 158, 0), (0, 52012215, 358517), (1, 316791, 64871612),
  (1, 106860250, 40731374), (2, 158, 0), (2, 92, 0), (0, 6683544650, 14267346298),
  (1, 3213047, 82616506), (2, 158, 0), (2, 60, 0), (0, 26183, 31851),
  (2, 96, 0), (2, 96, 0), (1, 26342162, 179929718), (0, 840100023, 1729594038),
  (2, 120, 0), (2, 120, 0)]

private theorem pass27 : Checked (part 27 1) 4 5 9 := by
  apply checked (cs := cert27)
  decide +kernel

private def cert28 : List Cert := [
  (2, 48, 0), (2, 48, 0), (2, 48, 0), (2, 48, 0),
  (2, 108, 0), (0, 823, 7987), (1, 286178330, 2867821), (1, 9140506, 1117487982),
  (2, 92, 0), (1, 321249, 1863028090), (1, 237489620, 423059821), (1, 29543956, 3628460732),
  (0, 421639706, 16418998), (2, 254, 0), (2, 48, 0), (2, 48, 0),
  (1, 140119471, 348446966), (0, 51973551, 223314614), (1, 237489572, 1435601262), (0, 840457840, 227508918)]

private theorem pass28 : Checked (part 28 1) 4 7 9 := by
  apply checked (cs := cert28)
  decide +kernel

private def cert29 : List Cert := [
  (2, 48, 0), (2, 48, 0), (2, 48, 0), (2, 48, 0),
  (1, 35775007, 14588794), (2, 194, 0), (2, 174, 0), (2, 108, 0),
  (0, 812663, 3952351), (2, 194, 0), (2, 158, 0), (2, 92, 0),
  (2, 60, 0), (1, 72988954, 8201582), (2, 48, 0), (2, 48, 0),
  (0, 57099946, 41140718), (1, 40226999, 3667507388), (0, 1784408, 83406970), (1, 19921, 69651829),
  (0, 456799026, 2773776057)]

private theorem pass29 : Checked (part 29 1) 4 4 13 := by
  apply checked (cs := cert29)
  decide +kernel

def portion1 := ((((part 15 1) ++ ((part 16 1) ++ (part 17 1))) ++ (((part 18 1) ++ (part 19 1)) ++ ((part 20 1) ++ (part 21 1)))) ++ ((((part 22 1) ++ (part 23 1)) ++ ((part 24 1) ++ (part 25 1))) ++ (((part 26 1) ++ (part 27 1)) ++ ((part 28 1) ++ (part 29 1)))))
theorem covered1 : Checked portion1 51 52 152 := (merge (merge (merge pass15 (merge pass16 pass17)) (merge (merge pass18 pass19) (merge pass20 pass21))) (merge (merge (merge pass22 pass23) (merge pass24 pass25)) (merge (merge pass26 pass27) (merge pass28 pass29))))
end Qwe.Rauzy.Seven
