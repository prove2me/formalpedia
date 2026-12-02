-- Prove2me | Theorems.hex_e9.hex_ce.Thm_UnitaryProducts_Corrector_two_frameMult_sub_half_pi
-- name    : UnitaryProducts.Corrector.two_frameMult_sub_half_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:10.734446+00:00
-- url     : https://prove2.me/theorems/e9ce694f-1f58-5c97-8ec7-1b4da7884760
-- title:
--   Corrector: two frame Mult sub half pi
-- statement:
--   At $x=\pi$: $2(\mathcal N(\pi)-\mathcal N(\pi/2)/2)=1/\pi-2/\pi^2$, that is, $2c_0$ at width
--   $\pi$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointFrame.lean#L50-L53
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointFrame.lean#L50-L53

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.Corrector.two_frameMult_sub_half_pi :
    2*(frameMult π-frameMult (π/2)/2) = 1/π-2/π^2 := by sorry
