-- Prove2me | Theorems.hex_ec.hex_ff.Thm_GlobalTheory_GlueSpan_glue_frPt
-- name    : GlobalTheory.GlueSpan.glue_frPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:04:00.202752+00:00
-- url     : https://prove2.me/theorems/ecffda9a-805b-5b81-8bed-8e44890d0fe4
-- title:
--   Glue Span: glue fr Pt
-- statement:
--   The Glue Span construction uses the glue fr Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvalAtNeZero.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvalAtNeZero.lean#L81-L91

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdIndepOfLawsM
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_13.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearRelationSectionsSpanEqStatement
import Definitions.hex_fd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalAtNeZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
noncomputable section
open GlobalTheory GlobalTheory.GlueSpan

theorem GlobalTheory.GlueSpan.glue_frPt : ∀ (D : D7) (T : CoreJ D) (j : ℕ) (a b : (D.host.E →+* ℂ) × ℕ → ℕ) (n m N : ℕ)
    (t g : Fin N → Rul (T.Q.Xo j) T.Q.c), (∀ i, t i ∈ sec (T.Q.Xo j) T.Q.c b m) →
    (∀ (p : TRing T.Q.c.F) (y : FrPt (T.Q.Xo j) T.Q.c p.R), Ideal.span (Set.range fun i => t i p y) = ⊤) →
    (∀ i, g i ∈ sec (T.Q.Xo j) T.Q.c (a + b) (n + m)) → (∀ i i', g i * t i' = g i' * t i) →
    ∃ h ∈ sec (T.Q.Xo j) T.Q.c a n, ∀ i, h * t i = g i := by sorry
