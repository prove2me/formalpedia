-- Prove2me | Theorems.hex_fc.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_local_unitary_of_matching_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_unitary_of_matching_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:54.264703+00:00
-- url     : https://prove2.me/theorems/fcc69d86-9c64-5143-a92c-1ff920f061d2
-- title:
--   S0: local unitary of matching zero
-- statement:
--   The S0 construction uses the local unitary of matching zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalUnitaryOfMatchingZero.lean#L236-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalUnitaryOfMatchingZero.lean#L236-L251

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_unitary_of_matching_zero (T : Forms0 D u)
    (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls 0) (Γ : GL (Fin (D.R.N 0)) D.host.E)
    (hΓ : Γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (hU : (T.cls0.y c).1⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) Γ * (T.cls0.y c2).1 ∈
      UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hP : Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat (Γ : Matrix _ _ D.host.E) (clsCrd D u 0 (Nat.zero_le _) c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c))
    (hPd : Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat (Γ : Matrix _ _ D.host.E) (Ld D u 0 (Nat.zero_le _) c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (Ld D u 0 (Nat.zero_le _) c))
    (hF : ∀ z (hz : z ∈ Ld D u 0 (Nat.zero_le _) c2), ∃ a : 𝓞 D.host.F, a ∉ (T.atT.eV v).1.asIdeal ∧
      ∃ h : (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • ((Γ : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z) ∈
          Ld D u 0 (Nat.zero_le _) c,
        (D.fm u).fv 0 v c (T.lv0.pr v c ⟨_, h⟩) =
          (D.fm u).fv 0 v c2 (T.lv0.pr v c2 ⟨(algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • z,
            Submodule.smul_mem _ _ hz⟩)) :
    bc (prV (E := D.host.E) (T.atT.eV v).1) ((T.cls0.y c).1⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) Γ * (T.cls0.y c2).1) ∈ T.cls0.lev.Uloc (T.atT.eV v).1 := by sorry
