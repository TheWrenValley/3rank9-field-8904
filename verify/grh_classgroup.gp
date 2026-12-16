\\ C6: class group of discriminant D, ASSUMING GRH (quadclassunit is conditional on GRH).
default(parisizemax, 4000000000);
D = -12917472494591949020215776961742617367;
Q = quadclassunit(D);
ok = Q[1] == 3665782692113140440 && Q[2] == [139680791499510, 6, 6, 3, 3, 3, 3, 3, 3];
r3 = #select(x -> x % 3 == 0, Q[2]);
print("h = ", Q[1]); print("Cl = ", Q[2]); print("3-rank = ", r3);
if(ok && r3 == 9, print("PASS C6 (assuming GRH)"), print("FAIL C6"); quit(1));
quit(0);
