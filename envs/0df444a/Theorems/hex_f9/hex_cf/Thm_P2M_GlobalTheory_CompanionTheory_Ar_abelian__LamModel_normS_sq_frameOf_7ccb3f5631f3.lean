-- Prove2me | Theorems.hex_f9.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_normS_sq_frameOf_7ccb3f5631f3
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_normS_sq_frameOf_7ccb3f5631f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:25.094465+00:00
-- url     : https://prove2.me/theorems/f9cf50f1-f026-5dc8-b0d2-608d36b30bf2
-- title:
--   P2 M Global Theory Companion Theory Ar abelian  Lam Model norm S sq frame Of 7ccb3f5631f3: P2 M Global Theory Companion Theory Ar abelian  Lam Model norm S sq frame Of 7ccb3f5631f3
-- statement:
--   The P2 M Global Theory Companion Theory Ar abelian  Lam Model norm S sq frame Of 7ccb3f5631f3 construction uses the P2 M Global Theory Companion Theory Ar abelian  Lam Model norm S sq frame Of 7ccb3f5631f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NormSSqFrameOf.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NormSSqFrameOf.lean#L50-L62

import Mathlib
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Definitions.hex_08.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AlgebraicLawsModuliSchemeGoodLevel
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_87.hex_ec.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NormSSqFrameOf
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.NormVectorIdentities.Items Formalism.L2.DIV
open scoped Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_normS_sq_frameOf_7ccb3f5631f3 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (A : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (v : InfinitePlace K) (hA : (A v).PosDef) (x : Fin n → K) :
    ((normS (Pi.basisFun K (Fin n)) (fun v => frameOf (A v)) v x ^ 2 : ℝ) : ℂ) =
      star (fun i => v.embedding (x i)) ⬝ᵥ (A v *ᵥ fun i => v.embedding (x i)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«abelian₂».«LamModel».«normS_sq_frameOf» := P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_normS_sq_frameOf_7ccb3f5631f3
