-- Prove2me | Theorems.hex_ee.hex_1c.Thm_GlobalTheory_T_boundedCuspidalHolomorphic_le_span_algebraicCuspSections
-- name    : GlobalTheory.T.boundedCuspidalHolomorphic_le_span_algebraicCuspSections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:25:47.03196+00:00
-- url     : https://prove2.me/theorems/ee1c2fdb-f161-57c4-bd8e-bf34247b8129
-- title:
--   T: bounded Cuspidal Holomorphic le span algebraic Cusp Sections
-- statement:
--   The T construction uses the bounded Cuspidal Holomorphic le span algebraic Cusp Sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSecStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSecStatement.lean#L10-L11

import Mathlib
import Definitions.hex_79.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSec
import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_dd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedCuspidalHolomorphicLeSpanAlgebraicCuspSecStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.boundedCuspidalHolomorphic_le_span_algebraicCuspSections : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∀ w : WeightFamilies.Wt D j, w.LastPos → 0 < w.n → holSub0 (T.U j σ).X (laU (T.U j σ) (wtA w) w.n) ≤ Submodule.span ℂ (rdU (T.U j σ) '' {f | f ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n ∧ rdU (T.U j σ) f ∈ holSub0 (T.U j σ).X (laU (T.U j σ) (wtA w) w.n)}) := by sorry
