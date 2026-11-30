-- Prove2me | Theorems.hex_fd.hex_fe.Thm_UpperTheory_V_U3_exists_normalised
-- name    : UpperTheory.V.U3.exists_normalised
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:54.313985+00:00
-- url     : https://prove2.me/theorems/fdfea2a4-d8bc-555a-840e-4ef964e3a2f9
-- title:
--   U3: exists normalised
-- statement:
--   The U3 construction uses the exists normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/NormEx.lean#L155-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/NormEx.lean#L155-L217

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_21.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MatGstar
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.exists_normalised :
    ∀ {G R : Type} [Group G] [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (η : G →* ℤˣ) (Ψ : G →* (IsLocalRing.ResidueField R)ˣ) (c g₁ : G) (r : G →* GG 3 R), IsUnit (2 : R) → Marks η Ψ c g₁ →
      (GG.map (IsLocalRing.residue R)).comp r = r0 η Ψ →
    ∃ h : GL (Fin 3) R, CongOne (IsLocalRing.maximalIdeal R) h ∧ Normalised c g₁ (conjBy h r) := by sorry
