-- Prove2me | Theorems.hex_df.hex_6b.Thm_OAI_Thorp_Fourier_Family_integrated_kernel
-- name    : OAI.Thorp.Fourier.Family.integrated_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T04:38:40.725091+00:00
-- url     : https://prove2.me/theorems/df6b806c-c3e3-4759-aa75-74efb59ec046
-- title:
--   Character kernels of a Fourier family act on its members as $\delta_{ij}$ times the identity
-- statement:
--   Let $G$ be a finite group with a Fourier family $(\rho_i)_{i\in\widehat{G}}$: a finite index set $\widehat{G}$ and, for each $i$, a finite-dimensional complex inner product space $V_i$ of dimension $d_i>0$ with an irreducible unitary representation $\rho_i$ of $G$, such that $\rho_i\cong\rho_j$ only if $i=j$, and such that $\sum_i d_i\chi_i(g)$ equals $|G|$ for $g=1$ and $0$ otherwise, where $\chi_i(g)=\operatorname{tr}\rho_i(g)$. Let
--   $$k_i(g)=\frac{d_i}{|G|}\,\chi_i(g^{-1})$$
--   be the character kernel of $\rho_i$. Then for all $i,j\in\widehat{G}$,
--
--   $$
--   \sum_{g\in G}k_i(g)\,\rho_j(g)=\begin{cases}\mathrm{id}_{V_j}, & i=j,\\ 0, & i\ne j.\end{cases}
--   $$
--
--   In other words, the isotypic projector $P_i=\sum_g k_i(g)\rho(g)$ acts as the identity on the member $\rho_i$ of the family and kills every other member. This is the basic computation behind the Fourier decomposition on $G$: from it one derives that the $P_i$ are idempotent, mutually annihilating and sum to the identity in every representation, i.e. that they are the projections onto the isotypic components.
--
--   **Formalization Note** The left-hand side is `integrated (F.rep j) (F.kernel i)`, with `integrated ρ f = ∑ g, f g • ρ g`; the right-hand side is `if i = j then 1 else 0` in `Module.End ℂ (F.Space j)`. The family is a structure `F : Family G` whose fields encode the hypotheses listed above.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/ThorpShuffle/FourierFamilies.lean#L78-L98

import Mathlib
import Definitions.hex_37.hex_c0.Def_ThorpFirstReciprocal
import Definitions.hex_d3.hex_45.Def_OAI_Probability_ThorpShuffle_Model
import Definitions.hex_2c.hex_04.Def_OAI_Probability_ThorpShuffle_PairAveraging
import Definitions.hex_9b.hex_c9.Def_OAI_Probability_ThorpShuffle_Walsh
import Definitions.hex_5e.hex_d8.Def_OAI_Probability_ThorpShuffle_Support
import Definitions.hex_89.hex_d6.Def_OAI_Probability_ThorpShuffle_ConditionalFlow
import Definitions.hex_24.hex_e8.Def_OAI_Probability_ThorpShuffle_FiniteExpectation
import Definitions.hex_95.hex_82.Def_OAI_Probability_ThorpShuffle_WalshFlow
import Definitions.hex_5f.hex_14.Def_OAI_Probability_ThorpShuffle_FreshCoins
import Definitions.hex_9d.hex_a7.Def_OAI_Probability_ThorpShuffle_HalfHistories
import Definitions.hex_59.hex_ad.Def_OAI_Probability_ThorpShuffle_NoiseEnergy
import Definitions.hex_51.hex_29.Def_OAI_Probability_ThorpShuffle_EnergyDecay
import Definitions.hex_db.hex_b3.Def_OAI_Probability_ThorpShuffle_MarginalEnergy
import Definitions.hex_6d.hex_67.Def_OAI_Probability_ThorpShuffle_ConditionalLaw
import Definitions.hex_70.hex_af.Def_OAI_Probability_ThorpShuffle_TaggedCompletion
import Definitions.hex_14.hex_d1.Def_OAI_Probability_ThorpShuffle_Reachability
import Definitions.hex_e2.hex_4d.Def_OAI_Probability_ThorpShuffle_Cyclic
import Definitions.hex_ac.hex_0e.Def_OAI_Probability_ThorpShuffle_Tableaux
import Definitions.hex_92.hex_ed.Def_OAI_Probability_ThorpShuffle_Specht
import Definitions.hex_6a.hex_97.Def_OAI_Probability_ThorpShuffle_Polytabloids
import Definitions.hex_ff.hex_ed.Def_OAI_Probability_ThorpShuffle_Irreducibility
import Definitions.hex_cf.hex_e7.Def_OAI_Probability_ThorpShuffle_Classification
import Definitions.hex_d0.hex_a1.Def_OAI_Probability_ThorpShuffle_LinearExtensions
import Definitions.hex_9d.hex_c0.Def_OAI_Probability_ThorpShuffle_ExtensionBounds
import Definitions.hex_47.hex_72.Def_OAI_Probability_ThorpShuffle_PartitionBounds
import Definitions.hex_90.hex_80.Def_OAI_Probability_ThorpShuffle_DegreeBounds
import Definitions.hex_63.hex_14.Def_OAI_Probability_ThorpShuffle_FirstMoment
import Definitions.hex_8e.hex_90.Def_OAI_Probability_ThorpShuffle_Reynolds
import Definitions.hex_32.hex_ea.Def_OAI_Probability_ThorpShuffle_FourierFamilies

open OAI OAI.Thorp OAI.Thorp.Fourier OAI.Thorp.Fourier.Family
universe uG uE uV
open scoped BigOperators ComplexConjugate InnerProductSpace
open Filter Topology
open scoped Classical
variable {G : Type} [Group G] [Fintype G] (F : Family G)

theorem OAI.Thorp.Fourier.Family.integrated_kernel (i j : F.Index) : integrated (F.rep j) (F.kernel i) = if i = j then 1 else 0 := by sorry
