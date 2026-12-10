-- Prove2me | Theorems.hex_ea.hex_13.Thm_GlobalTheory_Mem_Col2_TwP_til_tw
-- name    : GlobalTheory.Mem.Col2.TwP.til_tw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:08:59.600701+00:00
-- url     : https://prove2.me/theorems/ea13cff3-4f0a-5f90-836d-c34bb79001e3
-- title:
--   Tw P: til tw
-- statement:
--   The Tw P construction uses the til tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMMulVecFix.lean#L253-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMMulVecFix.lean#L253-L377

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.Col2.TwP.til_tw (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) {l0 : I.Law0 l} {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop} {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)}
    {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)} {T : Formalism.L2.Herm.TwChTied (I.rec7 l Z) inQ} {J : Formalism.L2.Herm.TwChJointS T H}
    {W : TwFormsTiedS (I.rec7 l Z) (I.tw l l0 Z) T J F} {Lv : SymmetricTwistedLevelData W}
    (hF : ∀ u, I.StdF l Z u (F u) ∧ I.StdLvC l Z u (F u)) (hW : I.StdW l Z l0 W) (hLv : I.StdLv l Z l0 Lv)
    (u : B.Word) (a : I.ι) (ha : a ≠ I.mu0) (h1 : 1 ≤ B.R.m)
    (K : ClassesAtPrimes (I.fm l u a) (badQ (I.rec7 l Z) (T.Q a)))
    (hK : I.ReadsP a K.lev.Lb K.lev.U K.lev.chi (fun c => (K.y c).1) K.lat fun c s => (K.stabI c s).1)
    {k : T.Ch u a B.R.m → GA B (B.R.N B.R.m)}
    (hR : I.Reads u a B.R.m (T.chOf u a B.R.m) (fun β => (W.ch u a ha B.R.m h1 le_rfl β).lev.Lb)
      (fun β => (W.ch u a ha B.R.m h1 le_rfl β).lev.U) (fun β => (W.ch u a ha B.R.m h1 le_rfl β).lev.chi)
      (fun c => ((W.ch u a ha B.R.m h1 le_rfl (T.chOf u a B.R.m c)).y ⟨c, rfl⟩).1)
      (fun c s => ((W.ch u a ha B.R.m h1 le_rfl (T.chOf u a B.R.m c)).stabI ⟨c, rfl⟩ s).1) k)
    (hT : ∀ β (d : XPt (B.primes X) B.R I.sel (I.tup a)) (g' : GA B (B.R.N B.R.m - 1)) (g : GA B (B.R.N B.R.m)), PtOf g' d →
        IsExt (I.rec7 l Z) (z0 X u) (inclE (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F)) g'.1 g.1 →
        PtOf (g * k β) (tilF I.sel (I.tup a) u d)) :
    ∃ Tl : SymmetricTwistedTiltedData Lv u a ha h1 K, Tl.z0 = TC.z0 X u ∧
      ∀ (φ : (I.chain l u a).cls B.R.m → (I.chain l u a).Y B.R.m → ℂ) c s s',
        IsTr (atInf (Formalism.L2.Forms.embT (I.rec7 l Z)) (Tl.ga c).1.1) (twYS T F u a B.R.m le_rfl s') (twYS T F u a B.R.m le_rfl s) →
        (I.per l u a).evz φ c s =
          ((((W.ch u a ha B.R.m h1 le_rfl (T.chOf u a B.R.m ((I.fm l u a).til c))).lev.chi (Tl.ka c))⁻¹ : ℂˣ) : ℂ) *
            φ ((I.fm l u a).til c) s' := by sorry
