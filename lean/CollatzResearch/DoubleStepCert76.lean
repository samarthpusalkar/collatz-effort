import CollatzResearch.DoubleStepCert76A
import CollatzResearch.DoubleStepCert76B
import CollatzResearch.DoubleStepCert76C
import CollatzResearch.DoubleStepCert76D

namespace CollatzResearch

/-- **Kernel-Verified 3-Run Clearance (`B = 76`, `T = 2^68`):**
Every single one of the `2851` 3-run congruence classes at bit-width `B = 76`
either drops analytically below `2^68` or is certified by a pure-kernel phase trace to drop `< 2^68`.
Zero `sorry`, zero `native_decide`, zero custom axioms! -/
theorem clearance_76_68 : DoubleStepClearance 76 (2 ^ 68) := by
  intro a b ha1 haB hab hb0
  by_cases h0 : a ≤ 23
  · exact clearance_76_A a b (by omega) h0 hab hb0
  ·
    by_cases h1 : a ≤ 38
    · exact clearance_76_B a b (by omega) h1 hab hb0
    ·
      by_cases h2 : a ≤ 52
      · exact clearance_76_C a b (by omega) h2 hab hb0
      ·
        exact clearance_76_D a b (by omega) haB hab hb0

end CollatzResearch
