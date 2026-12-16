import SmallGenerator
import SmallTenth
import SmallLink
import SmallSeed

/-! No probabilistic estimates remain as assumptions. -/
namespace SmallBias

theorem sampler : Generator := with_sampler dnfs
theorem tenth : Tenth := tenth_of_generator sampler
theorem binarySeed : BinarySeed := seed_of_tenth tenth

#print axioms sampler
#print axioms tenth
#print axioms binarySeed
end SmallBias
