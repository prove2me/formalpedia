-- Prove2me | Theorems.hex_e3.hex_4c.Thm_GlobalTheory_EigArith_exists_eigBasis
-- name    : GlobalTheory.EigArith.exists_eigBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:59.458071+00:00
-- url     : https://prove2.me/theorems/e34c39f8-e5bc-53a9-862e-d42f8b060e97
-- title:
--   Eig Arith: exists eig Basis
-- statement:
--   The Eig Arith construction uses the exists eig Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L398-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L398-L496

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix

theorem GlobalTheory.EigArith.exists_eigBasis : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Type) [Field F] [NumberField F], Nonempty (E →+* F) →
    ∀ (bar : 𝓞 E ≃+* 𝓞 E) (Φ : Set (E →+* F)),
    (∀ σ τ : E →+* F, (∀ α : 𝓞 E, τ (α : E) = σ ((bar α : 𝓞 E) : E)) → (σ ∈ Φ ↔ τ ∉ Φ)) →
    ∀ {N : ℕ} (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ) (J : Matrix (Fin N) (Fin N) ℤ), IsUnit J.det →
    (∀ α, (ρ α).transpose * J = J * ρ (bar α)) → ∀ p : ℕ, p.Prime →
    ∃ (n : ℕ) (P Q : Matrix (Fin N) (Fin N) F), n ≠ 0 ∧
      EigBasis ρ J (fun τ => if τ ∈ Φ then vDiff E p else 0) p n P Q := by sorry
