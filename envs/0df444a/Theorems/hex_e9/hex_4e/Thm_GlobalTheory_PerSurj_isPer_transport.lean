-- Prove2me | Theorems.hex_e9.hex_4e.Thm_GlobalTheory_PerSurj_isPer_transport
-- name    : GlobalTheory.PerSurj.isPer_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:40:32.022484+00:00
-- url     : https://prove2.me/theorems/e94e80c5-dbdd-516c-b140-446d51332006
-- title:
--   Per Surj: is Per transport
-- statement:
--   The Per Surj construction uses the is Per transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectivePeriodMapAbelianVarietyLattice.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectivePeriodMapAbelianVarietyLattice.lean#L13-L20

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianPullback
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechClassOfQuasiPeriodicHolomorphicCoverStatement
import Definitions.hex_d2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSubPiHermitianOfLatticeAddHomStatement
import Definitions.hex_6e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFrameLogDerivativeQuasiPeriodicStatement
import Definitions.hex_1a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivePeriodMapAbelianVarietyLattice
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PerSurj

theorem GlobalTheory.PerSurj.isPer_transport {A : Over (Sp ℂ)} {g : ℕ} (ex₀ : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ A))
    (Λ₀ : Submodule ℤ (Fin g → ℂ))
    (h₀ : ∀ p : Λ₀ →+ ℂ, ∃ x, IsPer ex₀ Λ₀ x p) :
    ∀ (ex : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ A)) (Λ : Submodule ℤ (Fin g → ℂ)),
      ex = ex₀ → Λ = Λ₀ → ∀ p : Λ →+ ℂ, ∃ x, IsPer ex Λ x p := by sorry
