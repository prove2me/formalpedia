-- Prove2me | Theorems.hex_dd.hex_1b.Thm_UpperTheory_V_HV_compOrd
-- name    : UpperTheory.V.HV.compOrd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:20:03.330022+00:00
-- url     : https://prove2.me/theorems/dd1b1ded-7a0d-5361-9845-bc1af7614fd1
-- title:
--   HV: comp Ord
-- statement:
--   The HV construction uses the comp Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CompOrd.lean#L88-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CompOrd.lean#L88-L122

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_ce.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.compOrd :
    ∀ (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (χ : DirichletCharacter O N) (r : ℕ), r.Prime →
      orderOf (comp r χ) ∣ Nat.totient (ordProj[r] N) ∧ (∃ k, orderOf (comp 2 χ) = 2 ^ k) ∧
      (¬ r ∣ orderOf (comp r χ) → orderOf (comp r χ) ∣ r - 1 ∧ (comp r χ).conductor ∣ r) ∧
      ∀ l s : ℕ, l.Prime → l ≠ r → χ ^ l ^ s = 1 → comp r χ ≠ 1 → r ≡ 1 [MOD l] ∧ (comp r χ).conductor = r := by sorry
