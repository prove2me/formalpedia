-- Prove2me | Theorems.hex_f7.hex_45.Thm_GlobalTheory_Published_JacquetShalikaRigidity_perm
-- name    : GlobalTheory.Published.JacquetShalikaRigidity.perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:38:55.652397+00:00
-- url     : https://prove2.me/theorems/f7458ad0-02ce-57df-ba6a-df602512cb66
-- title:
--   Jacquet Shalika Rigidity: perm
-- statement:
--   The Jacquet Shalika Rigidity construction uses the perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/StrongMultiplicityOne.lean#L214-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/StrongMultiplicityOne.lean#L214-L224

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.Published.JacquetShalikaRigidity.perm (h : JacquetShalikaRigidity) (P Q : List (Σ a, CG E a)) (hP : ∀ p ∈ P, 1 ≤ p.1) (hQ : ∀ p ∈ Q, 1 ≤ p.1)
    (hw : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B : (Σ a, CG E a) → Multiset ℂˣ,
      (∀ p ∈ P, p.2.HasSat w (B p)) ∧ (∀ p ∈ Q, p.2.HasSat w (B p)) ∧ (P.map B).sum = (Q.map B).sum) : P.Perm Q := by sorry
