module

public import PalomarSolution

/-!
# Axioms

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The axioms behind the 11 statements of `PalomarSolution` and behind the numbered results of
*The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760). Only `propext`,
`Classical.choice` and `Quot.sound` occur.
-/

/-! ### The 11 statements of the Palomar challenge -/

#print axioms PalomarStsV4.main_thm_1_1
#print axioms PalomarStsV4.main_thm_1_1_log
#print axioms PalomarStsV4.main_thm_1_2_ratio
#print axioms PalomarStsV4.main_thm_1_2_count
#print axioms PalomarStsV4.main_thm_1_3
#print axioms PalomarStsV4.main_thm_1_3_log
#print axioms PalomarStsV4.lemma_2_1_independent
#print axioms PalomarStsV4.lemma_2_1_bounds
#print axioms PalomarStsV4.lemma_2_1_sum
#print axioms PalomarStsV4.lemma_2_1_finite_ledger
#print axioms PalomarStsV4.prop_2_2

/-! ### Theorem 1.1 -/

#print axioms StsV4.Main.main_thm_1_1
#print axioms StsV4.Main.main_thm_1_1_log
#print axioms StsV4.Main.log_count

/-! ### Theorem 1.2 -/

#print axioms StsV4.Main.main_thm_1_2_ratio
#print axioms StsV4.Main.main_thm_1_2_count

/-! ### Theorem 1.3 -/

#print axioms StsV4.Main.main_thm_1_3
#print axioms StsV4.Main.main_thm_1_3_log

/-! ### Theorem 1.4 (i), (ii), (iii) -/

#print axioms StsV4.Main.theorem_1_4_i
#print axioms StsV4.Main.theorem_1_4_ii
#print axioms StsV4.Main.theorem_1_4_iii_factorial_moments
#print axioms StsV4.Main.theorem_1_4_iii_poisson_prob
#print axioms StsV4.Main.theorem_1_4_iii_poisson_positive

/-! ### Lemma 2.1 -/

#print axioms StsV4.QH_eq
#print axioms StsV4.pattern_bounds
#print axioms StsV4.QH_eq_sum_col
#print axioms StsV4.finite_ledger_factorized

/-! ### Proposition 2.2 -/

#print axioms StsV4.Main.prop_2_2

/-! ### Theorem 4.1 -/

#print axioms StsV4.Pinning.LocalLaw.theorem_4_1

/-! ### Proposition 5.1 -/

#print axioms StsV4.Main.proposition_5_1
#print axioms StsV4.Colour.Moments.palette_moments

/-! ### Proposition 5.7, and its form for the deletion scheme -/

#print axioms StsV4.Colour.Disjoint.proposition57
#print axioms StsV4.Host.SchemeBridge.schemeMoments

/-! ### Proposition 5.8 and Corollary 5.9 -/

#print axioms StsV4.Gap.proposition_5_8
#print axioms StsV4.Gap.corollary_5_9

/-! ### Proposition 6.2, 6.3 and Corollary 6.4, for given data and without hypotheses -/

#print axioms StsV4.Three.Reduction.proposition62
#print axioms StsV4.Three.TwoReserves.proposition63
#print axioms StsV4.Main.proposition_6_2
#print axioms StsV4.Main.proposition_6_3
#print axioms StsV4.Main.corollary_6_4

/-! ### Theorem 7.1 -/

#print axioms StsV4.Host.SchemeBridge.theorem_7_1_unconditional

/-! ### Proposition 7.13 and the two versions of `W` -/

#print axioms StsV4.Host.SchemeBridge.proposition_7_13_unconditional
#print axioms StsV4.Host.SchemeBridge.W_eq_pairW
#print axioms StsV4.Host.SchemeBridge.fourth_moment

/-! ### The inputs of Theorem 1.4 -/

#print axioms StsV4.Host.ConfigBridge.inputs
