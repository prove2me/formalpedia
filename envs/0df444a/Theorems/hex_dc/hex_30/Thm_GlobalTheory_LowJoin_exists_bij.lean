-- Prove2me | Theorems.hex_dc.hex_30.Thm_GlobalTheory_LowJoin_exists_bij
-- name    : GlobalTheory.LowJoin.exists_bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:17:54.017121+00:00
-- url     : https://prove2.me/theorems/dc30b4df-724c-5f9e-8857-49ec8c1693cd
-- title:
--   Low Join: exists bij
-- statement:
--   The Low Join construction uses the exists bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousOfCond.lean#L206-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousOfCond.lean#L206-L247

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeClasses
import Definitions.hex_b7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndex
import Definitions.hex_73.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRationStatement
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistParahoricChainLastStepsAgreeColumnsStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueCompletionMatrixOfRationalTwistAutStatement
import Definitions.hex_6a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstStepCompletionRepresentativesEqOneStatement
import Definitions.hex_4b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativeMemPreviousIndexSetStatement
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSameDoubleCosetCompletionRowRepresentativesStatement
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativesNormalFormModUnipotentStatement
import Definitions.hex_e6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalDoubleCosetRepresentativeBoundsStatement
import Definitions.hex_7f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistIndexRepresentativeOfBoundsStatement
import Definitions.hex_73.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousOfCond
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowJoin
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S₀ : Set ℕ} {mu : Tup X.F X.E X.K S₀}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {s : ℕ}

theorem GlobalTheory.LowJoin.exists_bij (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hsel : IsSel X sel) (hs : cst.sharp = true) (hL : L.Ok Ch sel mu cst G s)
    (hprod : IdxIsProd sel mu s L) (hone : ∀ j b (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → L.h j b P = 1)
    {T : Type} (P : T → rowSG Pr sel mu) (hinj : Function.Injective P) (hoff : ∀ i, (P i).1 ∉ Pr.vGs)
    (hall : ∀ Q : rowSG Pr sel mu, Q.1 ∉ Pr.vGs → ∃ i, P i = Q)
    (C : T → ℕ → Type) (Rel : ∀ i j, AutY X R j → C i j → Prop)
    (ha : ∀ i j, j ≤ s → ∀ b : L.β j, ∃ y, Rel i j (L.h j b (P i)) y)
    (hb : ∀ i j, j ≤ s → Nonempty (L.β j) → ∀ y, ∃ b, Rel i j (L.h j b (P i)) y)
    (hc : ∀ i j, j ≤ s → ∀ γ γ' y y', Rel i j γ y → Rel i j γ' y' → (γ = γ' ↔ y = y'))
    (hd : ∀ i j, j < s → Nonempty (L.β j) → Nonempty (C i (j + 1)) →
      ∃ γ : AutY X R (j + 1), Bdd Pr (j + 1) (P i).1 γ ∧ ∃ al : L.β j, FiniteSumNonzeroLargeDepth Ch sel mu cst j (P i) (L.h j al (P i)) γ)
    (he : ∀ i j, j < s → Nonempty (C i (j + 1)) → Nonempty (C i j)) (j : ℕ) (hj : j ≤ s) :
    ∃ φ : L.β j → ∀ i, C i j, Function.Bijective φ ∧ ∀ b i, Rel i j (L.h j b (P i)) (φ b i) := by sorry
