import Qwe.PaperSevenForest0

/-! §9.1. Certify just the two components of the graph. The supplemental
per-vertex parity check in Appendix A.2 is intentionally independent. -/
namespace Qwe.PaperExchange
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem graph77_b2_forest : forestPart 178 = true := by decide +kernel
theorem graph77_b3_forest : forestPart 179 = true := by decide +kernel
theorem graph77_b4_forest : forestPart 180 = true := by decide +kernel
theorem graph77_b5_forest : forestPart 181 = true := by decide +kernel
theorem graph77_b6_forest : forestPart 182 = true := by decide +kernel
theorem graph77_b7_forest : forestPart 183 = true := by decide +kernel
theorem graph77_b8_forest : forestPart 184 = true := by decide +kernel
theorem graph77_b9_forest : forestPart 185 = true := by decide +kernel
theorem graph77_ba_forest : forestPart 186 = true := by decide +kernel
theorem graph77_c1_forest : forestPart 193 = true := by decide +kernel
theorem graph77_c2_forest : forestPart 194 = true := by decide +kernel
theorem graph77_c3_forest : forestPart 195 = true := by decide +kernel
theorem graph77_c4_forest : forestPart 196 = true := by decide +kernel
theorem graph77_c5_forest : forestPart 197 = true := by decide +kernel

end Qwe.PaperExchange
