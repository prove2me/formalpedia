-- Prove2me | Theorems.hex_e7.hex_e7.Thm_UpperTheory_V_Pr_natCast_place
-- name    : UpperTheory.V.Pr.natCast_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:17:08.504245+00:00
-- url     : https://prove2.me/theorems/e7e7340d-7928-5f2c-a23c-23cc159df356
-- title:
--   Pr: nat Cast place
-- statement:
--   The Pr construction uses the nat Cast place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/CrDefs.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/CrDefs.lean#L99-L103

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Pr
variable {k E Ω : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Field Ω] [Algebra k Ω] [Algebra E Ω] [Algebra k E]
  [IsScalarTower k E Ω]

theorem UpperTheory.V.Pr.natCast_place {A : ValuationSubring Ω} {v : W.Plc E} (h : IsPlaceOver A v) (m : ℕ) :
    A.valuation (m : Ω) < 1 ↔ ((m : ℕ) : 𝓞 E) ∈ v.asIdeal := by sorry
