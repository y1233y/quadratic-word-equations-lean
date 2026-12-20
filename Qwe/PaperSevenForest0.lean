import Qwe.PaperExchange77

/-! §9.1. Certify just the two components of the graph. The supplemental
per-vertex parity check in Appendix A.2 is intentionally independent. -/
namespace Qwe.PaperExchange
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def forestPart (e : Nat) := (branch graph77 e).all graph77.test

theorem graph77_21_forest : forestPart 33 = true := by decide +kernel
theorem graph77_31_forest : forestPart 49 = true := by decide +kernel
theorem graph77_32_forest : forestPart 50 = true := by decide +kernel
theorem graph77_41_forest : forestPart 65 = true := by decide +kernel
theorem graph77_42_forest : forestPart 66 = true := by decide +kernel
theorem graph77_43_forest : forestPart 67 = true := by decide +kernel
theorem graph77_51_forest : forestPart 81 = true := by decide +kernel
theorem graph77_52_forest : forestPart 82 = true := by decide +kernel
theorem graph77_53_forest : forestPart 83 = true := by decide +kernel
theorem graph77_54_forest : forestPart 84 = true := by decide +kernel
theorem graph77_61_forest : forestPart 97 = true := by decide +kernel
theorem graph77_62_forest : forestPart 98 = true := by decide +kernel
theorem graph77_63_forest : forestPart 99 = true := by decide +kernel
theorem graph77_64_forest : forestPart 100 = true := by decide +kernel
theorem graph77_65_forest : forestPart 101 = true := by decide +kernel
theorem graph77_71_forest : forestPart 113 = true := by decide +kernel
theorem graph77_72_forest : forestPart 114 = true := by decide +kernel
theorem graph77_73_forest : forestPart 115 = true := by decide +kernel
theorem graph77_74_forest : forestPart 116 = true := by decide +kernel
theorem graph77_75_forest : forestPart 117 = true := by decide +kernel
theorem graph77_76_forest : forestPart 118 = true := by decide +kernel
theorem graph77_81_forest : forestPart 129 = true := by decide +kernel
theorem graph77_82_forest : forestPart 130 = true := by decide +kernel
theorem graph77_83_forest : forestPart 131 = true := by decide +kernel
theorem graph77_84_forest : forestPart 132 = true := by decide +kernel
theorem graph77_85_forest : forestPart 133 = true := by decide +kernel
theorem graph77_86_forest : forestPart 134 = true := by decide +kernel
theorem graph77_87_forest : forestPart 135 = true := by decide +kernel
theorem graph77_91_forest : forestPart 145 = true := by decide +kernel
theorem graph77_92_forest : forestPart 146 = true := by decide +kernel
theorem graph77_93_forest : forestPart 147 = true := by decide +kernel
theorem graph77_94_forest : forestPart 148 = true := by decide +kernel
theorem graph77_95_forest : forestPart 149 = true := by decide +kernel
theorem graph77_96_forest : forestPart 150 = true := by decide +kernel
theorem graph77_97_forest : forestPart 151 = true := by decide +kernel
theorem graph77_98_forest : forestPart 152 = true := by decide +kernel
theorem graph77_a1_forest : forestPart 161 = true := by decide +kernel
theorem graph77_a2_forest : forestPart 162 = true := by decide +kernel
theorem graph77_a3_forest : forestPart 163 = true := by decide +kernel
theorem graph77_a4_forest : forestPart 164 = true := by decide +kernel
theorem graph77_a5_forest : forestPart 165 = true := by decide +kernel
theorem graph77_a6_forest : forestPart 166 = true := by decide +kernel
theorem graph77_a7_forest : forestPart 167 = true := by decide +kernel
theorem graph77_a8_forest : forestPart 168 = true := by decide +kernel
theorem graph77_a9_forest : forestPart 169 = true := by decide +kernel
theorem graph77_b1_forest : forestPart 177 = true := by decide +kernel

end Qwe.PaperExchange
