SELECT id, IFF(amount > 0, amount, 0) AS paid FROM orders
