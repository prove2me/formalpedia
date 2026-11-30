-- Prove2me | Theorems.hex_f8.hex_ee.Thm_DirichletBridge_complexSmoothCoreJet_gradient
-- name    : DirichletBridge.complexSmoothCoreJet_gradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:42:56.691738+00:00
-- url     : https://prove2.me/theorems/f8ee0324-0704-53aa-bb24-9cb7fdcad6de
-- title:
--   Dirichlet Bridge: complex Smooth Core Jet gradient
-- statement:
--   The Dirichlet Bridge construction uses the complex Smooth Core Jet gradient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7894-L7912
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7894-L7912

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexSmoothCoreJet_gradient (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω)
    (i : Fin 2) :
    complexGradient Ω i (complexSmoothCoreJet Ω p) =ᵐ[volume.restrict Ω]
      fun z => fderiv ℝ (complexCoreFunction Ω p) z (direction i) := by sorry
