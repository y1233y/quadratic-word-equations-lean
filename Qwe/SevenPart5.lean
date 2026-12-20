import Qwe.SevenPart5Start
import Qwe.SevenCheck

/-! Encoded witnesses. Qwe.SevenCheck independently enumerates the inputs. -/
namespace Qwe.Rauzy.Seven
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private def cert82 : List Cert := [
  (2, 24, 0), (1, 280090855, 1023735100), (0, 113051342, 460398), (2, 60, 0),
  (2, 24, 0), (2, 230, 0), (2, 230, 0), (2, 24, 0),
  (2, 214, 0), (2, 206, 0), (1, 3343655, 14034286), (2, 24, 0),
  (1, 29547168, 3358355004), (1, 8943859, 178105722), (0, 1661793635, 427374), (2, 24, 0),
  (1, 2569621, 35310965), (0, 205269, 180918)]

private theorem pass82 : Checked (part 82 1) 3 5 10 := by
  apply checked (cs := cert82)
  decide +kernel

private def cert83 : List Cert := [
  (1, 7366326, 13749927), (2, 218, 0), (1, 1841974, 2613904502), (1, 13375317, 4436149),
  (2, 254, 0), (0, 13364157397, 2433670460), (1, 25913957, 653091062), (1, 29465198, 247038702),
  (2, 218, 0), (0, 6690079392, 212655482), (0, 4661898200, 55500092), (2, 182, 0),
  (2, 108, 0), (2, 182, 0), (2, 182, 0), (0, 3328676184, 1555644790),
  (2, 108, 0), (1, 4376789, 788854076), (0, 57112304, 3094698975), (2, 218, 0)]

private theorem pass83 : Checked (part 83 1) 5 6 9 := by
  apply checked (cs := cert83)
  decide +kernel

private def cert84 : List Cert := [
  (2, 24, 0), (2, 24, 0), (0, 103869671, 2277690), (2, 194, 0),
  (1, 558797, 339981628), (2, 194, 0), (2, 60, 0), (2, 24, 0),
  (0, 207739303, 240091830), (0, 840108277, 244286134), (0, 3360606879, 917167482), (2, 24, 0),
  (2, 24, 0), (2, 182, 0), (2, 116, 0), (2, 174, 0),
  (2, 108, 0), (1, 136917, 2713054524), (2, 24, 0), (1, 10282347, 134586),
  (1, 20111824, 129348796)]

private theorem pass84 : Checked (part 84 1) 4 4 13 := by
  apply checked (cs := cert84)
  decide +kernel

private def cert85 : List Cert := [
  (2, 24, 0), (2, 48, 0), (2, 40, 0), (0, 558642383, 1929992380),
  (2, 24, 0), (0, 1625376, 4444397), (0, 835237607, 816134332), (2, 24, 0),
  (2, 48, 0), (2, 40, 0), (2, 230, 0), (2, 24, 0),
  (2, 214, 0), (2, 206, 0)]

private theorem pass85 : Checked (part 85 1) 3 0 11 := by
  apply checked (cs := cert85)
  decide +kernel

private def cert86 : List Cert := [
  (2, 24, 0), (2, 48, 0), (2, 40, 0), (2, 96, 0),
  (2, 24, 0), (2, 80, 0), (2, 72, 0), (0, 4469825887, 428169404),
  (2, 24, 0), (2, 48, 0), (2, 40, 0), (0, 3250832, 967640302),
  (2, 24, 0), (0, 418141551, 681916604), (0, 208107131, 2995946222)]

private theorem pass86 : Checked (part 86 1) 4 0 11 := by
  apply checked (cs := cert86)
  decide +kernel

private def cert87 : List Cert := [
  (2, 24, 0), (1, 29841591, 4841837), (1, 2231, 65788604), (0, 407907, 1732845),
  (2, 24, 0), (1, 146260844, 1885550), (0, 3250299, 2941293), (2, 218, 0),
  (2, 24, 0), (1, 1167822572, 886382), (0, 1681269343, 205494), (2, 186, 0),
  (2, 24, 0), (2, 96, 0), (2, 96, 0), (2, 24, 0),
  (2, 134, 0), (2, 134, 0), (2, 134, 0)]

private theorem pass87 : Checked (part 87 1) 3 4 12 := by
  apply checked (cs := cert87)
  decide +kernel

private def cert88 : List Cert := [
  (2, 48, 0), (2, 48, 0), (2, 48, 0), (2, 48, 0),
  (0, 1672520047, 1853806), (2, 234, 0), (1, 79597359, 973855932), (1, 318407628, 1904818492),
  (1, 51403643, 1196820662), (2, 218, 0), (1, 35830640, 99434870), (1, 561290864, 1770600764),
  (2, 120, 0), (0, 51326587, 3984305786), (1, 14775696, 86643310), (2, 48, 0),
  (2, 48, 0), (2, 134, 0), (2, 108, 0), (2, 134, 0),
  (2, 92, 0)]

private theorem pass88 : Checked (part 88 1) 2 6 13 := by
  apply checked (cs := cert88)
  decide +kernel

private def cert89 : List Cert := [
  (2, 24, 0), (2, 24, 0), (2, 48, 0), (2, 48, 0),
  (2, 40, 0), (2, 40, 0), (1, 1595, 9338), (2, 194, 0),
  (2, 24, 0), (2, 24, 0), (0, 1595, 9338), (2, 194, 0),
  (1, 3218555, 40223034), (2, 194, 0), (2, 186, 0), (2, 24, 0),
  (2, 48, 0), (2, 40, 0), (2, 134, 0), (2, 24, 0),
  (2, 134, 0), (2, 134, 0)]

private theorem pass89 : Checked (part 89 1) 1 2 19 := by
  apply checked (cs := cert89)
  decide +kernel

def portion5 := ((((part 75 1) ++ ((part 76 1) ++ (part 77 1))) ++ (((part 78 1) ++ (part 79 1)) ++ ((part 80 1) ++ (part 81 1)))) ++ ((((part 82 1) ++ (part 83 1)) ++ ((part 84 1) ++ (part 85 1))) ++ (((part 86 1) ++ (part 87 1)) ++ ((part 88 1) ++ (part 89 1)))))
theorem covered5 : Checked portion5 48 61 178 := (merge (merge (merge pass75 (merge pass76 pass77)) (merge (merge pass78 pass79) (merge pass80 pass81))) (merge (merge (merge pass82 pass83) (merge pass84 pass85)) (merge (merge pass86 pass87) (merge pass88 pass89))))
end Qwe.Rauzy.Seven
