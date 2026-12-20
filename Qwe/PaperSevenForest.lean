import Qwe.PaperSevenForest1
import Qwe.PaperSevenForest2
import Qwe.PaperSevenForest3

/-! §9.1. Certify just the two components of the graph. The supplemental
per-vertex parity check in Appendix A.2 is intentionally independent. -/
namespace Qwe.PaperExchange
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem graph77_forest : graph77.Certified := by
  have jobs : ((edges graph77.c.n).filter fun e => decide (e < 256)) =
      [33, 49, 50, 65, 66, 67, 81, 82, 83, 84, 97, 98, 99, 100, 101, 113, 114, 115, 116, 117, 118, 129, 130, 131, 132, 133, 134, 135, 145, 146, 147, 148, 149, 150, 151, 152, 161, 162, 163, 164, 165, 166, 167, 168, 169, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220] := by decide +kernel
  have cert : (((edges graph77.c.n).filter fun e => decide (e < 256)).all forestPart) = true := by
    rw [jobs]
    simp only [List.all_cons,List.all_nil,Bool.true_and,
      graph77_21_forest,
      graph77_31_forest,
      graph77_32_forest,
      graph77_41_forest,
      graph77_42_forest,
      graph77_43_forest,
      graph77_51_forest,
      graph77_52_forest,
      graph77_53_forest,
      graph77_54_forest,
      graph77_61_forest,
      graph77_62_forest,
      graph77_63_forest,
      graph77_64_forest,
      graph77_65_forest,
      graph77_71_forest,
      graph77_72_forest,
      graph77_73_forest,
      graph77_74_forest,
      graph77_75_forest,
      graph77_76_forest,
      graph77_81_forest,
      graph77_82_forest,
      graph77_83_forest,
      graph77_84_forest,
      graph77_85_forest,
      graph77_86_forest,
      graph77_87_forest,
      graph77_91_forest,
      graph77_92_forest,
      graph77_93_forest,
      graph77_94_forest,
      graph77_95_forest,
      graph77_96_forest,
      graph77_97_forest,
      graph77_98_forest,
      graph77_a1_forest,
      graph77_a2_forest,
      graph77_a3_forest,
      graph77_a4_forest,
      graph77_a5_forest,
      graph77_a6_forest,
      graph77_a7_forest,
      graph77_a8_forest,
      graph77_a9_forest,
      graph77_b1_forest,
      graph77_b2_forest,
      graph77_b3_forest,
      graph77_b4_forest,
      graph77_b5_forest,
      graph77_b6_forest,
      graph77_b7_forest,
      graph77_b8_forest,
      graph77_b9_forest,
      graph77_ba_forest,
      graph77_c1_forest,
      graph77_c2_forest,
      graph77_c3_forest,
      graph77_c4_forest,
      graph77_c5_forest,
      graph77_c6_forest,
      graph77_c7_forest,
      graph77_c8_forest,
      graph77_c9_forest,
      graph77_ca_forest,
      graph77_cb_forest,
      graph77_d1_forest,
      graph77_d2_forest,
      graph77_d3_forest,
      graph77_d4_forest,
      graph77_d5_forest,
      graph77_d6_forest,
      graph77_d7_forest,
      graph77_d8_forest,
      graph77_d9_forest,
      graph77_da_forest,
      graph77_db_forest,
      graph77_dc_forest]
  intro u m
  rw [show graph77.c.n - 4 = (graph77.c.n-5)+1 by decide,candidates] at m
  obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp m
  exact List.all_eq_true.mp (List.all_eq_true.mp cert e he) _ hu

end Qwe.PaperExchange
