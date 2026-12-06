-- Prove2me | Theorems.hex_f0.hex_72.Thm_GlobalTheory_TriangularFrames_IsTriangular_deg_insert
-- name    : GlobalTheory.TriangularFrames.IsTriangular.deg_insert
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:43:29.681501+00:00
-- url     : https://prove2.me/theorems/f072828a-28da-50aa-b5cd-58d78df0bd67
-- title:
--   Is Triangular: deg insert
-- statement:
--   The Is Triangular construction uses the deg insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L324-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L324-L454

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}

theorem GlobalTheory.TriangularFrames.IsTriangular.deg_insert [DecidableEq α] {k : Type} [Field k] [Algebra k Γ(C, ⊤)]
    [IsIntegral C] (hC : IsProjCurve k C) (H : IsTriangular v rk e g) (hT : ⨆ j, T j = ⊤)
    (hv : ∀ j, IsFrame (v j)) {S : Finset α} {a : α} (haS : a ∉ S) (ha : ∀ b ∈ S, rk b ≤ rk a)
    (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S)
    (hS' : ∀ c ∈ insert a S, ∀ b, rk b < rk c → b ∈ insert a S)
    (u : ∀ j j', Γ(C, T j ⊓ T j')ˣ) (hu : ∀ j j', g a j j' = u j j')
    (hL : LB.IsLB ⟨J, T, u⟩) :
    deg k (sub hv e (insert a S)).toMod = deg k (sub hv e S).toMod + degLB k ⟨J, T, u⟩ := by sorry
