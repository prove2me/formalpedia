-- Prove2me | Theorems.hex_f5.hex_7d.Thm_Formalism_MainNotions_Gaps_CC_Idx_IdxHyp_relIndex_g_ne
-- name    : Formalism.MainNotions.Gaps.CC.Idx.IdxHyp.relIndex_g_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:47:05.609233+00:00
-- url     : https://prove2.me/theorems/f57d5850-9480-56fc-98ff-4e20adf87435
-- title:
--   Idx Hyp: rel Index g ne
-- statement:
--   The Idx Hyp construction uses the rel Index g ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountIdx.lean#L1107-L1112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountIdx.lean#L1107-L1112

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
variable {P} {f : ℕ}

theorem Formalism.MainNotions.Gaps.CC.Idx.IdxHyp.relIndex_g_ne (h : IdxHyp P f) (S : P.Splits) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F))
    (hv : (P.gp i : 𝓞 F) ∈ v.asIdeal) : (P.Uloc S v).relIndex (levelV P.σ P.J v) ≠ 0 := by sorry
