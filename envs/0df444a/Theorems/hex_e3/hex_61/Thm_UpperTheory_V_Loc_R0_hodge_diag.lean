-- Prove2me | Theorems.hex_e3.hex_61.Thm_UpperTheory_V_Loc_R0_hodge_diag
-- name    : UpperTheory.V.Loc.R0.hodge_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:41:21.311488+00:00
-- url     : https://prove2.me/theorems/e3619b60-1fd7-5f4c-bb47-1ab03e2a7a91
-- title:
--   R0: hodge diag
-- statement:
--   The R0 construction uses the hodge diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L145-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L145-L187

import Definitions.hex_e6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemGKBot
import Definitions.hex_a1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFilDDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {l : ℕ} [Fact l.Prime]
variable {A : Type} [CommRing A] [Algebra ℚ_[l] A] {n : ℕ} {K : FinExt l}
  {ρ : ↥(GK K) →* GL (Fin n) A} {κ : Fin n → ↥(GK K) →* Aˣ}
  (hρ : ∀ g, (ρ g : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun a => (κ a g : A))
include hρ

theorem UpperTheory.V.Loc.R0.hodge_diag (w : Fin n → ℤ) (hw : Function.Injective w) (m : ℤ → ℕ)
    (hm1 : ∀ a, m (w a) = 1) (hm0 : ∀ i, (∀ a, w a ≠ i) → m i = 0)
    (hF : ∀ a i, (i ≤ w a → FilD (GK K).subtype (chRep (κ a)) i = Ddr (GK K).subtype (chRep (κ a))) ∧
      (w a < i → FilD (GK K).subtype (chRep (κ a)) i = ⊥))
    (hB : ∀ a, ∃ x ∈ Ddr (GK K).subtype (chRep (κ a)), ∀ y ∈ Ddr (GK K).subtype (chRep (κ a)),
      ∃! c : A ⊗[ℚ_[l]] ↥K.1, y = smulD A K c x) :
    HodgeType K (colRep ρ) m := by sorry
