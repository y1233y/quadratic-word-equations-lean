import Qwe.PaperSevenForest0

/-! §9.1. Certify just the two components of the graph. The supplemental
per-vertex parity check in Appendix A.2 is intentionally independent. -/
namespace Qwe.PaperExchange
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem graph77_c6_forest : forestPart 198 = true := by decide +kernel
theorem graph77_c7_forest : forestPart 199 = true := by decide +kernel
theorem graph77_c8_forest : forestPart 200 = true := by decide +kernel
theorem graph77_c9_forest : forestPart 201 = true := by decide +kernel
theorem graph77_ca_forest : forestPart 202 = true := by decide +kernel
theorem graph77_cb_forest : forestPart 203 = true := by decide +kernel
theorem graph77_d1_forest : forestPart 209 = true := by decide +kernel
theorem graph77_d2_forest : forestPart 210 = true := by decide +kernel
theorem graph77_d3_forest : forestPart 211 = true := by decide +kernel
theorem graph77_d4_forest : forestPart 212 = true := by decide +kernel

end Qwe.PaperExchange
