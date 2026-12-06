-- Prove2me | Theorems.hex_ef.hex_41.Thm_GlobalTheory_TwBridge_Lev_dc_iff
-- name    : GlobalTheory.TwBridge.Lev.dc_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:45:52.064395+00:00
-- url     : https://prove2.me/theorems/ef412730-35c1-5a6f-8080-cd8aa3af8c4f
-- title:
--   Lev: dc iff
-- statement:
--   The Lev construction uses the dc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricLevelsCharactersDoubleCosetsAgreeRation.lean#L234-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricLevelsCharactersDoubleCosetsAgreeRation.lean#L234-L268

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_95.hex_d1.Thm_GlobalTheory_SymSupport_mem_R_of_inR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k)
  {B : Type} [Fintype B] [DecidableEq B]

theorem GlobalTheory.TwBridge.Lev.dc_iff (hι : DenseRange ι) {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ} (hpos : ∀ a, pos a < n)
    {e : A ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos pos n) e) (J : Subgroup (GL (A ⊕ Fin c) k)) (hJ : KOne k _ ≤ J)
    (J₀ : Subgroup ((Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E))) (hJ₀ : ∀ γ, phi ι e γ ∈ J ↔ γ ∈ J₀)
    (γ γ' : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) :
    (∃ r ∈ Loc.R1 E n c, ∃ κ ∈ J₀, γ' = r * γ * κ) ↔ DoubleCoset.mk (GlobalTheory.RootEx.R k A c 1) J (phi ι e γ) =
      DoubleCoset.mk (GlobalTheory.RootEx.R k A c 1) J (phi ι e γ') := by sorry
