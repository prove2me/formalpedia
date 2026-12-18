-- Prove2me | Theorems.hex_f6.hex_aa.Thm_GlobalTheory_HeightCounting_Up_GoodPrimeSelection_heq_sigma_pow
-- name    : GlobalTheory.HeightCounting.Up.GoodPrimeSelection.heq_sigma_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:14:39.682127+00:00
-- url     : https://prove2.me/theorems/f6aaa53e-7164-58a3-849f-8ba6cfbd6012
-- title:
--   Good Prime Selection: heq sigma pow
-- statement:
--   The Good Prime Selection construction uses the heq sigma pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTwistOfSeedCharacterPowers.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTwistOfSeedCharacterPowers.lean#L26-L36

import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_f0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistOfSeedCharacterPowers
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.GoodPrimeSelection

theorem GlobalTheory.HeightCounting.Up.GoodPrimeSelection.heq_sigma_pow {Tw Tw' Y Y' : Type} (hTw : Tw = Tw') (hY : Y = Y')
    {RCG : Tw → Finset Y → Type} {RCG' : Tw' → Finset Y' → Type} {gR : ∀ i Q, CommGroup (RCG i Q)} {gR' : ∀ i Q, CommGroup (RCG' i Q)}
    {Ok : Tw → ℕ → Type} {Ok' : Tw' → ℕ → Type} {cO : ∀ i k, CommRing (Ok i k)} {cO' : ∀ i k, CommRing (Ok' i k)}
    (hRCG : HEq RCG RCG') (hgR : HEq gR gR') (hOk : HEq Ok Ok') (hcO : HEq cO cO')
    {p : Σ (i : Tw) (Q : Finset Y) (k : ℕ), RCG i Q →* (Ok i k)ˣ} {p' : Σ (i : Tw') (Q : Finset Y') (k : ℕ), RCG' i Q →* (Ok' i k)ˣ}
    (hp : HEq p p') (b : Bool) (c : ℤ) :
    HEq (⟨p.1, p.2.1, p.2.2.1, BlochKatoReduction.Gen.psiAt b (p.2.2.2 ^ c)⟩ : Σ (i : Tw) (Q : Finset Y) (k : ℕ), RCG i Q →* (Ok i k)ˣ)
      (⟨p'.1, p'.2.1, p'.2.2.1, BlochKatoReduction.Gen.psiAt b (p'.2.2.2 ^ c)⟩ : Σ (i : Tw') (Q : Finset Y') (k : ℕ), RCG' i Q →* (Ok' i k)ˣ) := by sorry
