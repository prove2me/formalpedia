-- Prove2me | Theorems.hex_ea.hex_b3.Thm_GlobalTheory_Mem_Col2_OneLevel_exists_gLevH
-- name    : GlobalTheory.Mem.Col2.OneLevel.exists_gLevH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:28.48787+00:00
-- url     : https://prove2.me/theorems/eab38443-85da-58b7-9312-c94ad1183e54
-- title:
--   One Level: exists g Lev H
-- statement:
--   The One Level construction uses the exists g Lev H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedTopLevelChain.lean#L278-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedTopLevelChain.lean#L278-L363

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfIffUnitaryDecoration
import Definitions.hex_c7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GloRhoZeroOfCompat
import Definitions.hex_42.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimesOverPlaces
import Definitions.hex_c5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricLevelBoundLe
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChrLast
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.OneLevel
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
  {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {Gc : ChGlob X R.m} {m2 : ℕ}
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Col2.OneLevel.exists_gLevH (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hL : L.Ok Ch sel mu cst Gc m2) (hsh : cst.sharp = true)
    (hc : Formalism.BasicNotions.CMData X.F X.E) {j : ℕ} (hj : j + 1 = R.m) [NeZero (R.N j)] (b : L.β j) (u : Pr.Word) (σ : X.K →+* ℂ)
    {Jm : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
    (J : StepLevel X.F X.E hc.sig Jm T f bad) (G : GLoc X.F X.E hc.sig Pr.g) (hJm : Jm = 1) (hpi : G.piG = Pr.piG)
    (hpsi : ∀ a v h (w : {w // w ∈ Pr.vGs}), w.1.under (𝓞 X.F) = v → ∀ n : ℕ,
      G.psi0 a v h (n : kv X.F v) = σ (Ch.psi0 w (n : 𝓞 X.E ⧸ w.1.asIdeal)))
    (hchi : ∀ a v h (w : {w // w ∈ Pr.vGs}), w.1.under (𝓞 X.F) = v → ∀ (s : Fin R.m) (n : ℕ) (c : (𝓞 X.E ⧸ w.1.asIdeal)ˣ),
      (c : 𝓞 X.E ⧸ w.1.asIdeal) = n → G.chiB a v h s.1 (n : kv X.F v) = σ ((Ch.chi s w c : X.Kˣ) : X.K))
    (hLb : ∀ x, x ∈ J.Lb ↔ ∀ i : Fin (R.N j), ∃ r : 𝓞 X.E, x i = (r : X.E) ∧ (i.1 + 1 = R.N j → Pr.piT u ∣ r))
    (hU : J.U = levU hc (R.N j) (Pr.vT u) Pr.vGs (L.levG j b).grp)
    (hχ : ∀ x : J.U, ∃ (hJ : x.1 ∈ J0 hc (R.N j) (Pr.vT u)) (hm : (redG hc (R.N j) (Pr.vT u) Pr.vGs ⟨x.1, hJ⟩)⁻¹ ∈ (L.levG j b).grp),
      ((J.chi x : ℂˣ) : ℂ) = σ (((L.levG j b).chr ⟨_, hm⟩ : X.Kˣ) : X.K)) :
    ∃ (lamJ : ∀ (a : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)), (Pr.g a : 𝓞 X.F) ∈ v.asIdeal →
      JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false →* ℂˣ)
      (V : GLevH J G (fun _ v _ => JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false) lamJ),
      (∀ a v h, V.fr a v h = 1) ∧
      ∀ a v h M, ((lamJ a v h M : ℂˣ) : ℂ) = lamSym (G.psi0 a v h) (G.chiB a v h) R.k (rSD R) R.t j M.1.1 := by sorry
