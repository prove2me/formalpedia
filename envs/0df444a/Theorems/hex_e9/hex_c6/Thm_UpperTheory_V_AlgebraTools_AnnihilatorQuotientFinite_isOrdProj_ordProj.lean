-- Prove2me | Theorems.hex_e9.hex_c6.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_isOrdProj_ordProj
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.isOrdProj_ordProj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:13:03.164282+00:00
-- url     : https://prove2.me/theorems/e9c61645-a8af-4a36-a198-7f8b37bc1dab
-- title:
--   Annihilator Quotient Finite: is Ord Proj ord Proj
-- statement:
--   The Annihilator Quotient Finite construction uses the is Ord Proj ord Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/IsOrdProjZeroOfIsNilpotent.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/IsOrdProjZeroOfIsNilpotent.lean#L51-L55

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.isOrdProj_ordProj {I : Ideal R} {U : Module.End R M} (h : ∃ e, IsOrdProj I U e) :
    IsOrdProj I U (ordProj I U) := by sorry
