-- Prove2me | Theorems.hex_dc.hex_b3.Thm_PositivityTheory_Sph_unrAt_div
-- name    : PositivityTheory.Sph.unrAt_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:47.244743+00:00
-- url     : https://prove2.me/theorems/dcb37259-72f4-5d47-8a10-ae66f3a98d05
-- title:
--   Sph: unr At div
-- statement:
--   The Sph construction uses the unr At div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnrAtDiv.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnrAtDiv.lean#L18-L23

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_4e.hex_c1.Def_Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
import Definitions.hex_61.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnrAtDiv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem PositivityTheory.Sph.unrAt_div {χ χ' : Chr F E} {u : HeightOneSpectrum (𝓞 E)} (h : UnrAt χ u) (h' : UnrAt χ' u) :
    UnrAt (χ / χ') u := by sorry
