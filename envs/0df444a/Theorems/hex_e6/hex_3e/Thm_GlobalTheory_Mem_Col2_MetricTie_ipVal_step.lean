-- Prove2me | Theorems.hex_e6.hex_3e.Thm_GlobalTheory_Mem_Col2_MetricTie_ipVal_step
-- name    : GlobalTheory.Mem.Col2.MetricTie.ipVal_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:18:46.883983+00:00
-- url     : https://prove2.me/theorems/e63e1aa2-3af1-518f-8a43-7391e636b9a7
-- title:
--   Metric Tie: ip Val step
-- statement:
--   The Metric Tie construction uses the ip Val step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOfIsON.lean#L159-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOfIsON.lean#L159-L169

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MetricTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.DivisionValues Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
omit [NumberField E] [StarRing E] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.Col2.MetricTie.ipVal_step {lam' : ι → DomWeight n} (hl : nfAll lam = nfAll lam') {sh : ι → ℤ} (hsh : sh = shiftOf lam)
    {G : ι → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ τ, G τ = 1) (eY : Fr emb σ n → Frames G) (hY : ∀ y, (eY y).1 = y.1)
    (o : Frames G) (ho : o.IsON) (P Q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    ipVal emb σ lam (fun z => fnOf G sh (fun τ => (o.1 τ)⁻¹) P (eY z)) (fun z => fnOf G sh (fun τ => (o.1 τ)⁻¹) Q (eY z)) =
      nfAll lam' Q P := by sorry
