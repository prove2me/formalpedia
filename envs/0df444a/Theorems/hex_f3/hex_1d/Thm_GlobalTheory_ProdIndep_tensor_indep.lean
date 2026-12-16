-- Prove2me | Theorems.hex_f3.hex_1d.Thm_GlobalTheory_ProdIndep_tensor_indep
-- name    : GlobalTheory.ProdIndep.tensor_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:22:50.983229+00:00
-- url     : https://prove2.me/theorems/f31de677-c65e-55c2-b328-f2ac1741588e
-- title:
--   Prod Indep: tensor indep
-- statement:
--   The Prod Indep construction uses the tensor indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxFamilyLinearIndependentProductDegeneration.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxFamilyLinearIndependentProductDegeneration.lean#L18-L36

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_c4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyLinearIndependentProductDegeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd GlobalTheory.ProdUnif
open GlobalTheory GlobalTheory.ProdIndep
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.BoxIndep GlobalTheory.BoxFamIndep

theorem GlobalTheory.ProdIndep.tensor_indep (F O₁ O₂ : Type) [Field F] [CommRing O₁] [Algebra F O₁] [CommRing O₂] [Algebra F O₂]
    {A₁ A₂ : Type} {m n : ℕ} (β₁ : A₁ → Fin m → O₁) (β₂ : A₂ → Fin n → O₂)
    (h₁ : ∀ c : Fin m → F, (∀ α, ∑ l, c l • β₁ α l = 0) → c = 0)
    (h₂ : ∀ c : Fin n → F, (∀ α, ∑ l, c l • β₂ α l = 0) → c = 0) (c : Fin m × Fin n → F)
    (hc : ∀ α₁ α₂, ∑ a, c a • (β₁ α₁ a.1 ⊗ₜ[F] β₂ α₂ a.2) = 0) : c = 0 := by sorry
