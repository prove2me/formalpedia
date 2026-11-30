-- Prove2me | Theorems.hex_fd.hex_3e.Thm_UpperTheory_Reformulated_B_DualIntegralLattice_main
-- name    : UpperTheory.Reformulated.B.DualIntegralLattice.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:18.802706+00:00
-- url     : https://prove2.me/theorems/fd3e90fc-ed5d-5cae-8099-6a828440d82a
-- title:
--   Dual Integral Lattice: main
-- statement:
--   The Dual Integral Lattice construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DualIntegralLattice.lean#L225-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DualIntegralLattice.lean#L225-L307

import Mathlib
import Definitions.hex_9b.hex_d1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DualIntegralLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DualIntegralLattice.main :
    ∀ (E : Type) [inst : Field E] [inst_1 : NumberField E] (cc : E ≃+* E) (p R N : ℕ) [Fact (Nat.Prime p)],
      (1 : ℕ) ≤ R →
        ¬(↑p : ℤ) ∣ NumberField.discr E →
          ∀ (e : (Fin N → NumberField.RingOfIntegers E) →+ (Fin N → NumberField.RingOfIntegers E) →+ ZMod (p ^ R)),
            (∀ (a : NumberField.RingOfIntegers E) (x y : Fin N → NumberField.RingOfIntegers E),
                ((e : (Fin N → NumberField.RingOfIntegers E) → (Fin N → NumberField.RingOfIntegers E) →+ ZMod (p ^ R))
                        (a • x) :
                      (Fin N → NumberField.RingOfIntegers E) → ZMod (p ^ R))
                    y =
                  ((e : (Fin N → NumberField.RingOfIntegers E) → (Fin N → NumberField.RingOfIntegers E) →+ ZMod (p ^ R)) x :
                      (Fin N → NumberField.RingOfIntegers E) → ZMod (p ^ R))
                    ((NumberField.RingOfIntegers.mapRingEquiv cc :
                          NumberField.RingOfIntegers E → NumberField.RingOfIntegers E)
                        a •
                      y)) →
              (∀ (x : Fin N → NumberField.RingOfIntegers E),
                  (e : (Fin N → NumberField.RingOfIntegers E) → (Fin N → NumberField.RingOfIntegers E) →+ ZMod (p ^ R)) x =
                      (0 : (Fin N → NumberField.RingOfIntegers E) →+ ZMod (p ^ R)) →
                    ∃ (x' : Fin N → NumberField.RingOfIntegers E), x = p ^ R • x') →
                ∀ (O Ω : Type) [inst_3 : CommRing O] [IsDomain O] [IsLocalRing O] [inst_6 : Field Ω] [inst_7 : Algebra O Ω],
                  Function.Injective (⇑(Algebra.algebraMap O Ω) : O → Ω) →
                    ¬IsUnit (↑p : O) →
                      ∀ (σ : E →+* Ω),
                        (∀ (a : NumberField.RingOfIntegers E),
                            ∃ (o : O), (Algebra.algebraMap O Ω : O → Ω) o = (σ : E → Ω) (↑a : E)) →
                          ∃ (C : Matrix (Fin N) (Fin N) Ω),
                            (∀ (i j : Fin N), C i j ∈ (Algebra.algebraMap O Ω).range) ∧
                              ((Matrix.of : (Fin N → Fin N → Ω) → Matrix (Fin N) (Fin N) Ω) fun (i j : Fin N) ↦
                                    ∑ k : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E),
                                      (σ : E → Ω) (UpperTheory.Reformulated.B.DualIntegralLattice.dualInt E k) *
                                        (↑(((e :
                                                      (Fin N → NumberField.RingOfIntegers E) →
                                                        (Fin N → NumberField.RingOfIntegers E) →+ ZMod (p ^ R))
                                                    (Pi.single i
                                                      ((NumberField.RingOfIntegers.basis E :
                                                          Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E) →
                                                            NumberField.RingOfIntegers E)
                                                        k)) :
                                                  (Fin N → NumberField.RingOfIntegers E) → ZMod (p ^ R))
                                                (Pi.single j (1 : NumberField.RingOfIntegers E))).val :
                                          Ω)) *
                                  C =
                                (1 : Matrix (Fin N) (Fin N) Ω) := by sorry
