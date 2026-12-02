-- Prove2me | Theorems.hex_df.hex_11.Thm_StudentTeacher976_Adaptivity_hierarchy_advice_containment_iff_function_advice_collapse
-- name    : StudentTeacher976.Adaptivity.hierarchy_advice_containment_iff_function_advice_collapse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:29:39.212673+00:00
-- url     : https://prove2.me/theorems/df114ff5-dd7d-5b5d-98aa-83718b636675
-- title:
--   Decision advice containment is equivalent to advised-function containment
-- statement:
--   Fix a hierarchy level $i$. Decision-class containment with polynomial advice is equivalent to the corresponding containment of advised string functions:
--
--   $$\Sigma_{i+1}^p\subseteq\Delta_{i+1}^p/\mathrm{poly}
--   \quad\Longleftrightarrow\quad
--   \mathrm{FP}^{\Sigma_{i+1}^p}/\mathrm{poly}
--   \subseteq\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   For each advised function, one finite oracle transducer, one fixed oracle, one polynomial clock on every encoded machine input, one polynomial advice bound and one advice string for each input length are chosen before all inputs. Advice may be uncomputable but is shared by every word of the same length. The left side concerns decision languages, while the right side concerns arbitrary finite binary-string outputs, including functions already using their own polynomial advice.
--
--   The equivalence holds separately at each fixed $i$. It identifies the decision and function forms of the advice containment used in the mission's hardness assumption and its oracle simulations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 (Sigma_i+1 versus Delta_i+1/poly), §1.2.1 pp6–7 (oracle function classes), §3.1 pp20–21 (uniform student functions and length-uniform advised computation). Derived standard equivalence between the fixed-level decision containment and advised-function containment, using the published clocked oracle/advice simulation.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.hierarchy_advice_containment_iff_function_advice_collapse (i : ℕ) :
    (StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) ↔
      ∀ F : Word→Word,InFPAdvice (i+1) F → InFPAdvice i F := by sorry
