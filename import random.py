import random
def D(Num_Sides, Dice):
    return [random.randint(1, Num_Sides) for _ in range(Dice)]



#Variables
Dice_rolls = []
Dice = 128
Num_Sides = 128
num_rolls = 10000
#Constants
Total = 0
Dice_rolls = [[] for _ in range(Dice)]


for i2 in range(Dice):
    for i in range(num_rolls):
        roll = D(Num_Sides,1)[0]
        Dice_rolls[i2].append(roll)
        Total += roll

print(f"Estimated Average: {Dice * (Num_Sides + 1) / 2}")
print(f"Average number: {Total/len(Dice_rolls[0])}")