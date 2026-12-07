-- Prove2me | Theorems.hex_f7.hex_af.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_not_lamS_top_488d0cce8904
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_not_lamS_top_488d0cce8904
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:55.937101+00:00
-- url     : https://prove2.me/theorems/f7af02fb-0226-59e1-a3b5-fa9c1d7f20f1
-- title:
--   P2 M Global Theory Companion Theory Ar abelian  Lam Model not lam S top 488d0cce8904: P2 M Global Theory Companion Theory Ar abelian  Lam Model not lam S top 488d0cce8904
-- statement:
--   The P2 M Global Theory Companion Theory Ar abelian  Lam Model not lam S top 488d0cce8904 construction uses the P2 M Global Theory Companion Theory Ar abelian  Lam Model not lam S top 488d0cce8904 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NormSSqFrameOf.lean#L64-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/NormSSqFrameOf.lean#L64-L90

import Mathlib
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Definitions.hex_08.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AlgebraicLawsModuliSchemeGoodLevel
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_87.hex_ec.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NormSSqFrameOf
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

theorem P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_not_lamS_top_488d0cce8904 (K : Type) [Field K] [NumberField K] [StarRing K] (La : ℝ) :
    ¬ LamS (⊤ : Submodule (𝓞 K) (Fin 1 → K)) (fun _ => frameOf 1) La := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«abelian₂».«LamModel».«not_lamS_top» := P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_not_lamS_top_488d0cce8904
