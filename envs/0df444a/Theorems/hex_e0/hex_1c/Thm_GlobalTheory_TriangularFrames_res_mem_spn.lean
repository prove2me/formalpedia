-- Prove2me | Theorems.hex_e0.hex_1c.Thm_GlobalTheory_TriangularFrames_res_mem_spn
-- name    : GlobalTheory.TriangularFrames.res_mem_spn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:44:02.310125+00:00
-- url     : https://prove2.me/theorems/e01cde6f-9bb4-58d5-9c38-3967acf9097d
-- title:
--   Triangular Frames: res mem spn
-- statement:
--   The Triangular Frames construction uses the res mem spn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L58-L63

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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

theorem GlobalTheory.TriangularFrames.res_mem_spn (hv : ∀ j, IsFrame (v j)) {e : ∀ j, α ↪ κ j} {S : Finset α} {j : J}
    {V W : C.Opens} (h : V ≤ T j) (h' : W ≤ V) {x : Γ(F, V)} (hx : x ∈ spn v e S j h) :
    resM F h' x ∈ spn v e S j (h'.trans h) := by sorry
