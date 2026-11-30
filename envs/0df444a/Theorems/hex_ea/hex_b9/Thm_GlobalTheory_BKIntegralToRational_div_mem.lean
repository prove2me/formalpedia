-- Prove2me | Theorems.hex_ea.hex_b9.Thm_GlobalTheory_BKIntegralToRational_div_mem
-- name    : GlobalTheory.BKIntegralToRational.div_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:59:03.900822+00:00
-- url     : https://prove2.me/theorems/eab98c5b-afe3-5557-addd-20470fd69152
-- title:
--   BKIntegral To Rational: div mem
-- statement:
--   The BKIntegral To Rational construction uses the div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L130-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L130-L162

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BKIntegralToRational
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)
variable (ψ : GE D →* (D.ntw.Ok i k)ˣ) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i))
  (hψ : ∀ σ ∈ decAt D v, ψ σ = 1)
include hψ

theorem GlobalTheory.BKIntegralToRational.div_mem {f : ↥(decAt D v) → Fin D.R.r → D.ntw.O0 i}
    (hf : IsCrysCocycle (D.ntwbr i v hv) (D.loc (D.ntw.l i)) (latT D i s) f) {d : D.ntw.O0 i}
    (hd : d ≠ 0) :
    ∃ z : ReciprocityTheory.Gal.Z1 ((Gen.Trep i s k ψ).comp (decAt D v).subtype),
      (∀ g j, (z : ↥(decAt D v) → Fin D.R.r → KmodO (D.ntw.Ok i k)) g j = Submodule.Quotient.mk
        (algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k (f g j)) /
          algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k d))) ∧
      (Submodule.Quotient.mk z : ReciprocityTheory.Gal.H1 _) ∈ Gen.bk (bk0 D) i s k ψ v := by sorry
