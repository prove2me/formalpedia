-- Prove2me | Theorems.hex_e4.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticePartsOverBalls_keepsSup_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls.keepsSup_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:51.641078+00:00
-- url     : https://prove2.me/theorems/e4822918-6834-5902-bc00-69dfce96a159
-- title:
--   Lattice Parts Over Balls: keeps Sup iff
-- statement:
--   The Lattice Parts Over Balls construction uses the keeps Sup iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SupremumKeepingLattice.lean#L101-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SupremumKeepingLattice.lean#L101-L125

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_88.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {G : Type} [Group G] [Fintype G] (X : FormsL LL Ks WL W G)
variable {X}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls.keepsSup_iff {h : WL →ₗ[LL] WL} {hK : ∀ x ∈ X.WK, h x ∈ X.WK} {la : HeightOneSpectrum (𝓞 Ks)} :
    KeepsSup X h hK la ↔ (∀ f ∈ ball X la 1, onK X h hK f ∈ ball X la 1) ∧ ∀ g, h ∘ₗ X.ρ g = X.ρ g ∘ₗ h := by sorry
