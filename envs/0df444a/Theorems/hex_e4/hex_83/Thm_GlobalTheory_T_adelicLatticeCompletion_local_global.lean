-- Prove2me | Theorems.hex_e4.hex_83.Thm_GlobalTheory_T_adelicLatticeCompletion_local_global
-- name    : GlobalTheory.T.adelicLatticeCompletion_local_global
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:20:59.430012+00:00
-- url     : https://prove2.me/theorems/e4834449-5b55-5ec3-90f8-0ed93e879317
-- title:
--   T: adelic Lattice Completion local global
-- statement:
--   The T construction uses the adelic Lattice Completion local global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobalStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobalStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicLatticeCompletion_local_global : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (k : ℕ) (Λ : Submodule (𝓞 E) (Fin k → E)), Module.Finite (𝓞 E) Λ → (∀ u : Fin k → E ⊗[F] FiniteAdeleRing (𝓞 F) F, u ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Λ ↔ ∀ v : HeightOneSpectrum (𝓞 F), (fun i => prV (E := E) v (u i)) ∈ locLat v Λ) ∧ (Submodule.span E (Λ : Set (Fin k → E)) = ⊤ → ∀ x : Fin k → E, (∀ v : HeightOneSpectrum (𝓞 F), (fun i => inclE (F := F) (v.adicCompletion F) (x i)) ∈ locLat v Λ) → x ∈ Λ) ∧ ∀ a : E, (∀ v : HeightOneSpectrum (𝓞 F), inclE (F := F) (v.adicCompletion F) a ∈ intV E v) → a ∈ (algebraMap (𝓞 E) E).range := by sorry
