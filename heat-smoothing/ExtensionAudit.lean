import SmallTime
import Products

/-! Public statements and axiom audit for the extensions. -/
namespace HeatCube
#check (energyBound : EnergyBound)
#print axioms energyBound
#check (heatBound : HeatBound)
#print axioms heatBound
#check pairingBound
#print axioms pairingBound
#check generatorBound
#print axioms generatorBound
#check hilbertHeatBound
#print axioms hilbertHeatBound
#check hilbertGeneratorBound
#print axioms hilbertGeneratorBound
#check smallTimeBound
#print axioms smallTimeBound
#check Replicas.coordinateBound
#print axioms Replicas.coordinateBound
#check Replicas.coordinateHilbertBound
#print axioms Replicas.coordinateHilbertBound
end HeatCube
