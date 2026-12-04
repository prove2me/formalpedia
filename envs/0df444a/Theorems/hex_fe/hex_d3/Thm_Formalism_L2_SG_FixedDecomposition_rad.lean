-- Prove2me | Theorems.hex_fe.hex_d3.Thm_Formalism_L2_SG_FixedDecomposition_rad
-- name    : Formalism.L2.SG.FixedDecomposition.rad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:03.333348+00:00
-- url     : https://prove2.me/theorems/fed37b7d-9559-51eb-8058-fcfd239ef89e
-- title:
--   Fixed Decomposition: rad
-- statement:
--   The Fixed Decomposition construction uses the rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FixedDecomposition.lean#L334-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FixedDecomposition.lean#L334-L366

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_c8.hex_7c.Thm_Formalism_MainNotions_S_GramWordSpace_IsRadQQd_rad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
  (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') (v : InfinitePlace X.B.I.F)
variable {X q v}

theorem Formalism.L2.SG.FixedDecomposition.rad {wt : Fin D.R.k → Fin X.B.I.n → ℂ} (hwt : ∀ b, X.wfr u v b - wt b ∈ spanAt X v (lf D (X.Fu u)).fl.X)
    (hwo : ∀ b, ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) (wt b) = 0)
    (hon : ∀ a b, hJ (X.B.I.ε v) (wt a) (wt b) = if a = b then 1 else 0)
    (hN3 : ∀ y ∈ spanAt X v (lf D (X.Fu u)).fl.X, (∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rv X.B.I v (X.crd p)) y = 0) →
        y ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl))
    (w : Fin X.B.I.n → ℂ) (hw : ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) w = 0) :
    w - ∑ b, hJ (X.B.I.ε v) (wt b) w • wt b ∈ spanAt X v (Isp (lf D (X.Fu u)).fl (frq X q).fl) := by sorry
