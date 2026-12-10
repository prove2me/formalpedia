-- Prove2me | Theorems.hex_ed.hex_8c.Thm_Formalism_L2_Col_unfoldingPhi_comp_leftUnipotent_source
-- name    : Formalism.L2.Col.unfoldingPhi_comp_leftUnipotent_source
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:42:40.140733+00:00
-- url     : https://prove2.me/theorems/ed8cba3b-b295-5308-91d0-9a9a02d81a32
-- title:
--   Col: unfolding Phi comp left Unipotent source
-- statement:
--   The Col construction uses the unfolding Phi comp left Unipotent source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L109-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L109-L128

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}

theorem Formalism.L2.Col.unfoldingPhi_comp_leftUnipotent_source {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hu : ((qOf w.1 : ℕ) : 𝓞 X.E) ∉ w.1.asIdeal ^ 2)
    (hi : i + 2 ≤ R.m) {hal r : AutY X R i} (hbe : AutY X R (i + 1))
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp i w.1) hal) (x : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    omPhi Ch sel mu cst i w hal hbe (x ∘ₗ r.toLinearMap) =
      LocE.unitV (resChar (mu : Chr X.F X.E X.K) w.1) ((LinearEquiv.det r : X.Eˣ) : X.E) *
        lamRow Ch mu cst.sharp i w.1 ((hal⁻¹ * r * hal : AutY X R i)).toLinearMap * omPhi Ch sel mu cst i w hal hbe x := by sorry
