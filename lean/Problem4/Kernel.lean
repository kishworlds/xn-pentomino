/-
The finite core, checked by the Lean kernel (`decide +kernel`; no `native_decide`).
One theorem per linear part a (0 = translations, 1-3 = rotations, 4-7 = reflections / glide reflections).
-/
import Problem4.Check

namespace P4

theorem coreA0 : coreA 0 = true := by decide +kernel
theorem coreA1 : coreA 1 = true := by decide +kernel
theorem coreA2 : coreA 2 = true := by decide +kernel
theorem coreA3 : coreA 3 = true := by decide +kernel
theorem coreA4 : coreA 4 = true := by decide +kernel
theorem coreA5 : coreA 5 = true := by decide +kernel
theorem coreA6 : coreA 6 = true := by decide +kernel
theorem coreA7 : coreA 7 = true := by decide +kernel

theorem coreA_all : ∀ a < 8, coreA a = true := by
  intro a ha
  interval_cases a
  exacts [coreA0, coreA1, coreA2, coreA3, coreA4, coreA5, coreA6, coreA7]

end P4
