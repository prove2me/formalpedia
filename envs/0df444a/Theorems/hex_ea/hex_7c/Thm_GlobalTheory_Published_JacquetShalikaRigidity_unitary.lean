-- Prove2me | Theorems.hex_ea.hex_7c.Thm_GlobalTheory_Published_JacquetShalikaRigidity_unitary
-- name    : GlobalTheory.Published.JacquetShalikaRigidity.unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:09.538565+00:00
-- url     : https://prove2.me/theorems/ea7c9d30-6730-506a-a251-9cac83538585
-- title:
--   Jacquet Shalika Rigidity: unitary
-- statement:
--   The Jacquet Shalika Rigidity construction uses the unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/StrongMultiplicityOne.lean#L226-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/StrongMultiplicityOne.lean#L226-L243

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.LFun
open GlobalTheory GlobalTheory.Published
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open GlobalTheory.Published.JacquetShalikaRigidity

theorem GlobalTheory.Published.JacquetShalikaRigidity.unitary (h : JacquetShalikaRigidity) {ι κ : Type} [Fintype ι] [Fintype κ] {m : ι → ℕ} {m' : κ → ℕ}
    (π : ∀ i, CG E (m i)) (π' : ∀ j, CG E (m' j)) (hm : ∀ i, 1 ≤ m i) (hm' : ∀ j, 1 ≤ m' j)
    (hu : ∀ i, (π i).IsUnitary) (hu' : ∀ j, (π' j).IsUnitary) (ν : ℝ → HChar E) (hν : ∀ s, (ν s).IsAbsPow s)
    (t : ι → ℝ) (t' : κ → ℝ)
    (hw : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ (B : ι → Multiset ℂˣ) (B' : κ → Multiset ℂˣ),
      (∀ i, ((π i).twist (ν (t i))).HasSat w (B i)) ∧ (∀ j, ((π' j).twist (ν (t' j))).HasSat w (B' j)) ∧
        ∑ i, B i = ∑ j, B' j) :
    ∃ s : ι ≃ κ, ∀ i, (⟨m i, π i⟩ : Σ a, CG E a) = ⟨m' (s i), π' (s i)⟩ ∧ t i = t' (s i) := by sorry
