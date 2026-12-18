-- Prove2me | Theorems.hex_f2.hex_a5.Thm_GlobalTheory_Fam_TopLoc_locTop_eq_of_type
-- name    : GlobalTheory.Fam.TopLoc.locTop_eq_of_type
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:48:18.315198+00:00
-- url     : https://prove2.me/theorems/f2a5c246-069e-5d5a-8e27-b366cd0f21f0
-- title:
--   Top Loc: loc Top eq of type
-- statement:
--   The Top Loc construction uses the loc Top eq of type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryRowPairIdentity.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryRowPairIdentity.lean#L17-L48

import Mathlib
import Definitions.hex_10.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiStd
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocXiEqMulMidXi
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonemptyColCh
import Definitions.hex_d7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiStdEqConstMulLocXi
import Definitions.hex_67.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowChoiceValue
import Definitions.hex_ff.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowPairIdentity
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_87.hex_cd.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_sharp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData ValuativeRel
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.TopLoc

theorem GlobalTheory.Fam.TopLoc.locTop_eq_of_type : ∀ {X : Formalism.L2.Col.Fields} {Pr : Formalism.L2.Col.Primes X} {R : Formalism.BasicNotions.Ranks} (Ch : Formalism.L2.Col.Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S S' : Set ℕ} (mu : Formalism.L2.DIV.Tup X.F X.E X.K S) (mu' : Formalism.L2.DIV.Tup X.F X.E X.K S')
   (cst : Formalism.L2.Col.LocCst X (Formalism.L2.Col.rowSG Pr sel mu)) (cst' : Formalism.L2.Col.LocCst X (Formalism.L2.Col.rowSG Pr sel mu')) (P : Formalism.L2.Col.rowSG Pr sel mu) (P' : Formalism.L2.Col.rowSG Pr sel mu'),
   P.1 = P'.1 → P.1 ∈ Pr.vGs → cst.sharp = cst'.sharp →
   (∀ a, Formalism.L2.Col.IntAt P.1 a → cst.psi P (a / (Formalism.L2.Col.qOf P.1 : X.E)) = Formalism.L2.Col.psi0P Ch P.1 (Formalism.L2.Col.redP P.1 a)) →
   (∀ a, Formalism.L2.Col.IntAt P'.1 a → cst'.psi P' (a / (Formalism.L2.Col.qOf P'.1 : X.E)) = Formalism.L2.Col.psi0P Ch P'.1 (Formalism.L2.Col.redP P'.1 a)) →
   ∀ m2 y y', (∀ i, Formalism.L2.Col.IntAt P.1 ((Formalism.L2.Col.qOf P.1 : X.E) * y' i)) →
     GlobalTheory.TopStep.locTop Ch sel mu cst m2 P y y' = GlobalTheory.TopStep.locTop Ch sel mu' cst' m2 P' y y' := by sorry
