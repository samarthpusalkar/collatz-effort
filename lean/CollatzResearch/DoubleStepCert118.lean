import CollatzResearch.DoubleStepCert118A
import CollatzResearch.DoubleStepCert118B
import CollatzResearch.DoubleStepCert118C
import CollatzResearch.DoubleStepCert118D
import CollatzResearch.DoubleStepCert118E
import CollatzResearch.DoubleStepCert118F
import CollatzResearch.DoubleStepCert118G
import CollatzResearch.DoubleStepCert118H
import CollatzResearch.DoubleStepCert118I
import CollatzResearch.DoubleStepCert118J
import CollatzResearch.DoubleStepCert118K
import CollatzResearch.DoubleStepCert118L

namespace CollatzResearch

/-- **Kernel-Verified 3-Run Clearance (`B = 118`, `T = 2^68`):**
Every single one of the `6904` 3-run congruence classes at bit-width `B = 118`
either drops analytically below `2^68` or is certified by a pure-kernel phase trace to drop `< 2^68`.
Zero `sorry`, zero `native_decide`, zero custom axioms! -/
theorem clearance_118_68 : DoubleStepClearance 118 (2 ^ 68) := by
  intro a b ha1 haB hab hb0
  by_cases h0 : a ≤ 9
  · exact clearance_118_A a b (by omega) h0 hab hb0
  ·
    by_cases h1 : a ≤ 18
    · exact clearance_118_B a b (by omega) h1 hab hb0
    ·
      by_cases h2 : a ≤ 26
      · exact clearance_118_C a b (by omega) h2 hab hb0
      ·
        by_cases h3 : a ≤ 34
        · exact clearance_118_D a b (by omega) h3 hab hb0
        ·
          by_cases h4 : a ≤ 42
          · exact clearance_118_E a b (by omega) h4 hab hb0
          ·
            by_cases h5 : a ≤ 50
            · exact clearance_118_F a b (by omega) h5 hab hb0
            ·
              by_cases h6 : a ≤ 58
              · exact clearance_118_G a b (by omega) h6 hab hb0
              ·
                by_cases h7 : a ≤ 67
                · exact clearance_118_H a b (by omega) h7 hab hb0
                ·
                  by_cases h8 : a ≤ 76
                  · exact clearance_118_I a b (by omega) h8 hab hb0
                  ·
                    by_cases h9 : a ≤ 87
                    · exact clearance_118_J a b (by omega) h9 hab hb0
                    ·
                      by_cases h10 : a ≤ 102
                      · exact clearance_118_K a b (by omega) h10 hab hb0
                      ·
                        exact clearance_118_L a b (by omega) haB hab hb0

end CollatzResearch
