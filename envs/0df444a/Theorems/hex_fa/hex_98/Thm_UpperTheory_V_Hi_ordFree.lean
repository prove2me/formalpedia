-- Prove2me | Theorems.hex_fa.hex_98.Thm_UpperTheory_V_Hi_ordFree
-- name    : UpperTheory.V.Hi.ordFree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:57.377919+00:00
-- url     : https://prove2.me/theorems/fa981b0b-7b81-43d8-a55d-1ca829842160
-- title:
--   Hi: ord Free
-- statement:
--   The Hi construction uses the ord Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdFree.lean#L441-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdFree.lean#L441-L481

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
import Definitions.hex_a4.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsOrdinaryProjectorOfEventuallyPeriodic
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLinearPreimageOfSuccessiveApproximation
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAdicLimitMemAutomorphicSpace
import Definitions.hex_39.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UOperatorPowEventuallyInvariantModPow
import Definitions.hex_bc.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteIwahoriDoubleCosetRepresentatives
import Definitions.hex_82.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemValInOfInvariantAndValuesMemPow
import Definitions.hex_19.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSectionAutomorphicSpaceWithPrescribedValue
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.ordFree :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (A : Type) [CommRing A] [IsCNL A] (m : ℕ) (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ), X.I.ContChar θ → ∀ U, X.FinLevel U → X.Free τ θ U → Module.Finite A (X.Ord τ θ U) ∧ Module.Free A (X.Ord τ θ U) ∧ ∀ a ∈ X.I.P, Set.BijOn (X.U A m a) (X.Ord τ θ U) (X.Ord τ θ U) := by sorry
