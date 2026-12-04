-- Prove2me | Theorems.hex_dc.hex_81.Thm_GlobalTheory_Pst_BridgeInd_e_symm_conj
-- name    : GlobalTheory.Pst.BridgeInd.e_symm_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:34:09.173256+00:00
-- url     : https://prove2.me/theorems/dc81383b-6f71-588e-9731-a85ea9d5fac2
-- title:
--   Bridge Ind: e symm conj
-- statement:
--   The Bridge Ind construction uses the e symm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L319-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L319-L330

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω Gw O) (B' : LocBridge l E Ω Gw O') {g : GQ l} (hg : ∀ x, g (B.j x) = B'.j x)
include hg

theorem GlobalTheory.Pst.BridgeInd.e_symm_conj (h : ↥(GK B.Kw)) (h' : ↥(GK B'.Kw)) (hh : (h' : GQ l) = g * h * g⁻¹) :
    B'.e.symm h' = B.e.symm h := by sorry
