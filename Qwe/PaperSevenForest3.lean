import Qwe.PaperSevenForest0

/-! §9.1. Certify just the two components of the graph. The supplemental
per-vertex parity check in Appendix A.2 is intentionally independent. -/
namespace Qwe.PaperExchange
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem graph77_d5_forest : forestPart 213 = true := by decide +kernel
theorem graph77_d6_forest : forestPart 214 = true := by decide +kernel
theorem graph77_d7_forest : forestPart 215 = true := by decide +kernel
theorem graph77_d8_forest : forestPart 216 = true := by decide +kernel
theorem graph77_d9_forest : forestPart 217 = true := by decide +kernel
theorem graph77_da_forest : forestPart 218 = true := by decide +kernel
theorem graph77_db_forest : forestPart 219 = true := by decide +kernel
theorem graph77_dc_forest : forestPart 220 = true := by decide +kernel

end Qwe.PaperExchange
