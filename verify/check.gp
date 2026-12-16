\\ Claims C1-C4 in PARI/GP, independently of the Python checkers.
\\ Run from the repository root:  gp -q verify/check.gp
\\ Any failed check raises an error: "PARI ALL PASS" is not printed and gp exits with status 1.
default(parisizemax, 256000000);
read("data/curve_8904.gp");

\\ point (m/d^2, n/d^3), gcd(m,d)=1 -> form (m, B, (B^2-D)/(4m)); B odd, unique mod 2m, with
\\ B*d^3 = 2n+d^3 mod m (m odd) or mod 2m (m even, so d odd)
form(x, y, D) =
{
  my(d = sqrtint(denominator(x)), m = numerator(x), t = (2*y + 1)*d^3, B);
  if (d^2 != denominator(x) || denominator(t) != 1 || gcd(m, d) != 1 || m <= 0, error("C3: point"));
  if (m % 2 == 0,
    B = lift(Mod(t, 2*m) / Mod(d^3, 2*m)),
    B = lift(Mod(t, m) / Mod(d^3, m)); if (B % 2 == 0, B += m));
  if (B % 2 != 1 || (B^2 - D) % (4*m), error("C3: B"));
  Qfb(m, B, (B^2 - D)/(4*m));
}

main() =
{
  my(D = 4*A6 + 1, F, Id, G, H, basis, g, g2);
  if (D != -12917472494591949020215776961742617367, error("C1: D"));
  for (i = 1, #P, if (P[i][2]^2 + P[i][2] != P[i][1]^3 + A6, error("C1: point ", i)));
  print("C1 PASS");
  F = factor(-D);
  if (D % 4 != 1 || #F~ != 4 || vecmax(F[,2]) != 1, error("C2"));
  for (j = 1, 4, if (!isprime(F[j,1], 1), error("C2: not proved prime ", F[j,1])));
  print("C2 PASS  ", F[,1]~);
  Id = qfbred(Qfb(1, 1, (1 - D)/4));
  G = vector(#P, i, qfbred(form(P[i][1], P[i][2], D)));
  for (i = 1, #G, if (G[i] == Id || qfbpow(G[i], 3) != Id, error("C3: ", i)));
  print("C3 PASS");
  H = [Id]; basis = [];
  for (i = 1, #G,
    g = G[i];
    if (setsearch(Set(H), g), next);
    g2 = qfbcomp(g, g);
    H = concat([H, vector(#H, k, qfbcomp(H[k], g)), vector(#H, k, qfbcomp(H[k], g2))]);
    basis = concat(basis, [g]));
  if (#basis != 9 || #Set(H) != 3^9, error("C4"));
  print("C4 PASS  subgroup order ", #Set(H));
  print("PARI ALL PASS");
}
\\ Any error inside main() is caught here and turned into exit status 1.
iferr(main(), E, print("PARI FAIL: ", E); quit(1));
quit(0);
